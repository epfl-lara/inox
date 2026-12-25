/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.QuotientRules
public import Inox.Joined.ScalarPreds
public import Inox.Lowered.AnswersTyped
public import Inox.Joined.QuotModel
import all Inox.Semantics

@[expose] public section

/-!
# The refined results of the applications of the function values of the input

A variable of the input of a function type, as `h : Int => Int => {r : Int | r > 0}`, is lowered to the code
of its value, and its applications, also those of the results of its applications, to calls of the
dispatchers of the link at that code. The query says nothing of what these calls give, but the type of
the variable refines the results: here, `h(1)(2) > 0`.

`refAppX` states that refinement of each such call of the calls that have values (`appTermsOf`), where
the arguments and the result are integers or Booleans, and the predicate is one that `scalarSmt`
lowers. It rests on what the input says of the answers of the dispatchers (`AppsTyped`): at the code of
the value of a variable, they are the lowerings of the results of the value, of the refined types where
the arguments are typed (`Inox.Lowered.AnswersAt`), at any depth of applications.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Lowered Inox.TypedTerms

/-- What the input says of the answers of the dispatchers of the link `L`: for some codes, at the code
of the value of each variable of a function type, in the values `bs` of the variables of the query, the
answers of its dispatcher are typed as the type of the variable says (`AnswersAt`). -/
structure AppsTyped (R : InputRead) (L : Link) (O : Oracle) (G : Graph) (bs : List Binding) : Prop where
  typed : ∃ C Cd CT E, ∀ x y g T j, L.ctx R x = some (.Variable y, .code g) → R.vars.lookup x = some T →
    lookup_var bs y = .Ok (.IntV j) →
      AnswersAt O R.program (L.sig R) C Cd CT E (fun g ks k => L.runsB R g ks k = true) G g (R.tyOf x T) j
  /-- the graph answers the dispatchers -/
  answers : ∀ g p, (L.sig R).apps g = some p → ∃ gg, G g = some gg

/-- The parameters `Ts` are integers and Booleans, of the kinds `ks`. -/
def scalarKs : List Ty → List LK → Bool
  | [], [] => true
  | .IntegerType :: Ts, .int :: ks => scalarKs Ts ks
  | .BooleanType :: Ts, .bool :: ks => scalarKs Ts ks
  | _, _ => false

/-- The kind `k` is that of the integers or of the Booleans. -/
def scalarKind : LK → Bool
  | .int | .bool => true
  | _ => false

/-- The type is that of the integers. -/
def intTy : Option Ty → Bool
  | some .IntegerType => true
  | _ => false

/-- The function value that the term `z` holds where it is the variable of the query of a variable `x`
of the input of a function type, lowered to its code: the dispatcher that applies it and its type. -/
def baseFn (R : InputRead) (r : TermSteps) (L : Link) : SmtTerm → Option (Id × Ty × List SmtTerm)
  | .UConst s .Int => R.vars.findSome? fun (x, _) => match L.ctx R x, R.vars.lookup x with
    | some (.Variable y, .code g), some T =>
      if decide (s = nm y) && intTy ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y) then
        some (g, R.tyOf x T, [])
      else none
    | _, _ => none
  | _ => none

/-- The application of `A` whose term is `z`. -/
def refAppOf (A : List AppTerm) (z : SmtTerm) : Option AppTerm := A.find? fun a => decide (a.c = z)

/-- The function value that the term `z` holds, with the dispatcher that applies it, its type and the
conditions under which it is that value: one of a variable of the input (`baseFn`), or, in at most `n`
steps, the result of an application of `A` by the dispatcher `g` of such a value, of integers and Booleans,
of a type whose results are function values, of the codes of a dispatcher `g'`, which applies them. -/
def chainFn (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) :
    Nat → SmtTerm → Option (Id × Ty × List SmtTerm)
  | 0, _ => none
  | n + 1, z =>
    match baseFn R r L z with
    | some p => some p
    | none =>
      match refAppOf A z with
      | some a =>
        match chainFn R r L A n a.z, (L.sig R).apps a.s.name with
        | some (g, .FunctionType Ts (.FunctionType Ts' U), Gs), some (ks, .code g') =>
          if !a.s.app && decide (a.s.name = g) && scalarKs Ts ks && L.runsB R g ks (.code g') &&
              intTy (a.s.params.head?.map Prod.snd) then
            some (g', .FunctionType Ts' U, Gs ++ a.G)
          else none
        | _, _ => none
      | none => none

/-- The clause of the refinement of the result of the application `a` of `A`, where the dispatcher
applies a function value of `chainFn`, of integers and Booleans, to an integer or a Boolean that
`scalarSmt` lowers the predicate of: the predicate at the term of `a`, or one of the conditions. -/
def refAppClause (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) (a : AppTerm) :
    Option SmtTerm :=
  if a.s.app then none else
  match chainFn R r L A A.length a.z, (L.sig R).apps a.s.name with
  | some (g, .FunctionType Ts (.RefinementType y _ p), Gs), some (ks, k) =>
    if decide (a.s.name = g) && scalarKs Ts ks && scalarKind k && L.runsB R g ks k &&
        intTy (a.s.params.head?.map Prod.snd) then
      (scalarSmt y a.c p).bind fun s =>
        if __smtx_typeof (orAll (Gs ++ a.G) s) = .Bool then some (orAll (Gs ++ a.G) s) else none
    else none
  | _, _ => none

/-- The clauses of the refinements of the results of the applications of the calls `J` that have
values. -/
def refAppX (R : InputRead) (r : TermSteps) (L : Link) : OfCalls SmtTerm := fun J =>
  let A := appTermsOf (dataOf r) (sigsR r) J
  A.filterMap (refAppClause R r L A)

/-! ## Soundness -/

theorem baseFn_some {R : InputRead} {r : TermSteps} {L : Link} {z : SmtTerm} {g : Id} {T : Ty}
    {Gs : List SmtTerm} (h : baseFn R r L z = some (g, T, Gs)) :
    Gs = [] ∧ ∃ x y T0, z = .UConst (nm y) .Int ∧ L.ctx R x = some (.Variable y, .code g) ∧
      R.vars.lookup x = some T0 ∧ T = R.tyOf x T0 ∧
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .IntegerType := by
  unfold baseFn at h
  split at h
  swap
  · cases h
  next s =>
  obtain ⟨⟨x, _⟩, -, h1⟩ := List.exists_of_findSome?_eq_some h
  clear h
  simp only at h1
  split at h1
  · next y g' T' hc hT =>
    split at h1
    · next hb =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨rfl, hb⟩ := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      refine ⟨rfl, x, y, T', rfl, hc, hT, rfl, ?_⟩
      revert hb
      unfold intTy
      split <;> simp_all
    · cases h1
  · cases h1

theorem scalarKs_base : ∀ {Ts : List Ty} {ks : List LK}, scalarKs Ts ks = true →
    ∀ U ∈ Ts, Inox.Bridge.BaseTy U
  | [], [], _ => by simp
  | .IntegerType :: Ts, .int :: ks, h | .BooleanType :: Ts, .bool :: ks, h => by
    simp only [scalarKs] at h
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · trivial
    · exact scalarKs_base h U hU
  | [], _ :: _, h | _ :: _, [], h => by simp [scalarKs] at h

/-- Integers and Booleans are lowered to themselves, and are of their types. -/
theorem scalarKs_vks {K : CMap} {C : Codes} {CT : DCodes} {O : Oracle} {P : Program} {env : Env}
    (hO : O.Sound) : ∀ {Ts : List Ty} {ks : List LK} {us vs' : List Value}, scalarKs Ts ks = true →
      VKs K C ks us vs' CT → us = vs' ∧ O.have_types P env us Ts = true
  | [], [], [], [], _, _ => ⟨rfl, by rw [hO.have_types _ _ _ _ (by wf_leaf)]⟩
  | T :: Ts, k :: ks, u :: us, v' :: vs', hk, h => by
    have hb : ∀ U ∈ T :: Ts, Inox.Bridge.BaseTy U := scalarKs_base hk
    obtain ⟨h1, h2⟩ := h
    have ih := scalarKs_vks (K := K) (C := C) (CT := CT) (P := P) (env := env) hO (Ts := Ts) (ks := ks) (us := us) (vs' := vs')
      (by cases T <;> cases k <;> simp_all [scalarKs]) h2
    rw [hO.have_types _ _ _ _ (Inox.Bridge.have_types_base_wf hO env hb)]
    simp only [ih.2, Bool.and_true]
    cases T <;> cases k <;> simp only [scalarKs, reduceCtorEq] at hk <;> simp only [VK] at h1 <;>
      obtain ⟨⟨_, rfl⟩, rfl⟩ := h1 <;>
      exact ⟨by rw [ih.1], by rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [scalarKs] at h
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h | _, [], [], _ :: _, _, h
  | _, _ :: _, _ :: _, [], _, h => by simp [VKs] at h

theorem sig_eq_of_nameS {S : List Sig} (hS : (S.map Sig.name).Nodup) {s s' : Sig} (hs : s ∈ S)
    (hs' : s' ∈ S) (h : s.name = s'.name) : s = s' :=
  List.inj_on_of_nodup_map hS hs hs' h

/-- A call of a dispatcher answered by the graph, at a code, that gives a value: the answer of the graph
at the code and the values of the other arguments, which is the value of the call in the model. -/
theorem app_called [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {M : SmtModel} (hS : SigOk D S) (hcalls : ∀ m, CallsOk G O P D S m M) {a : AppTerm} (has : a.s ∈ S)
    (hac : a.c = spine (.UConst (nm a.s.name) (a.s.toDef D).ty) (a.z :: a.us))
    (hc : Called G O P D S M a.c) (happ : a.s.app = false)
    (hint : intTy (a.s.params.head?.map Prod.snd) = true) {gg : List Value → Result Value}
    (hg : G a.s.name = some gg) {j : Int} (hz : __smtx_model_eval M a.z = .Numeral j) :
    ∃ vs v, gg (.IntV j :: vs) = .Ok v ∧ __smtx_model_eval M a.c = trV D v := by
  obtain ⟨s, hs, us, vs, hcs, hus, hvs, n, v, hres⟩ := hc
  have hh := congrArg smtHead hcs
  have hx := congrArg smtArgs hcs
  rw [hac] at hh hx
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hh hx
  have hss : a.s = s := sig_eq_of_nameS hS.nodup has hs (nm_inj (SmtTerm.UConst.inj hh).1)
  subst hss hx
  rcases hres with ⟨hp, hf⟩ | ⟨ha, -⟩
  swap
  · rw [happ] at ha; cases ha
  match vs, hus, hvs with
  | v0 :: vs1, hus, hvs =>
    obtain ⟨T0, Ts, hps, hT0⟩ : ∃ T0 Ts, a.s.params.map Prod.snd = T0 :: Ts ∧ T0 = .IntegerType := by
      revert hint
      unfold intTy
      cases h : a.s.params with
      | nil => simp
      | cons p ps =>
        simp only [List.head?_cons, Option.map_some]
        split
        · next h' => intro; exact ⟨_, _, rfl, Option.some.inj h'⟩
        · simp
    rw [hps] at hvs
    obtain ⟨i, rfl⟩ := hasV_int (hT0 ▸ (List.forall₂_cons.mp hvs).1)
    simp only [List.map_cons, List.cons.injEq] at hus
    rw [hz] at hus
    simp only [trV, SmtValue.Numeral.injEq] at hus
    obtain ⟨rfl, hus⟩ := hus
    have hn : ¬ n ≤ 0 := fun hn => by rw [fcall_zero hn] at hf; cases hf
    refine ⟨vs1, v, by rw [← fcall_graph hg hn [] [] _]; exact hf, ?_⟩
    have hv := (hcalls n).1 a.s hs hp [] _ v (hps ▸ hvs) hf
    rw [hac, eval_spine M _ _ rfl, ← hv]
    simp only [List.map_cons, hz, hus, trV]

section
variable [FunTyping] {R : InputRead} {r : TermSteps} {L : Link} {G : Graph} {O : Oracle} {P : Program} {E : Env}
  {M : SmtModel} {A : List AppTerm} {C : Codes} {Cd : Vals} {CT : DCodes} {vs' : List Value}
  {bs : List Binding}

/-- The terms of the function values of `chainFn` hold their codes, at which the answers of their
dispatchers are typed, where their conditions don't hold. -/
theorem chainFn_sound (hO : O.Sound) (hS : SigOk (dataOf r) (sigsR r))
    (hcalls : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hA : AppTermsOk G O P (dataOf r) (sigsR r) M A)
    (hvars : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs) M)
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs)
    (hvs : List.Forall₂ (HasV (dataOf r)) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hT : ∀ x y g T j, L.ctx R x = some (.Variable y, .code g) → R.vars.lookup x = some T →
      lookup_var bs y = .Ok (.IntV j) → AnswersAt O R.program (L.sig R) C Cd CT E (fun g ks k => L.runsB R g ks k = true) G g (R.tyOf x T) j)
    (hAns : ∀ g p, (L.sig R).apps g = some p → ∃ gg, G g = some gg) :
    ∀ (n : Nat) (z : SmtTerm) (g : Id) (T : Ty) (Gs : List SmtTerm), chainFn R r L A n z = some (g, T, Gs) →
      (∀ x ∈ Gs, __smtx_model_eval M x ≠ .Boolean true) →
        ∃ j, __smtx_model_eval M z = .Numeral j ∧ AnswersAt O R.program (L.sig R) C Cd CT E (fun g ks k => L.runsB R g ks k = true) G g T j
  | 0, _, _, _, _, h, _ => by simp [chainFn] at h
  | n + 1, z, g, T, Gs, h, hG => by
    unfold chainFn at h
    split at h
    · next p hp =>
      cases h
      obtain ⟨-, x, y, T0, rfl, hc, hxT, rfl, hy⟩ := baseFn_some hp
      obtain ⟨v, hv, hvT⟩ := bind_lookup_typed _ vs' bs hbs hvs y _ hy
      obtain ⟨j, rfl⟩ := hasV_int hvT
      exact ⟨j, (hvars y _ hy _ hv).trans rfl, hT x y g T0 j hc hxT hv⟩
    · next hb =>
      split at h
      swap
      · cases h
      next a ha =>
      have haA : a ∈ A := List.mem_of_find?_eq_some ha
      have haz : a.c = z := by simpa using List.find?_some ha
      split at h
      swap
      · cases h
      next g0 Ts Ts' U Gs0 ks g' h1 h2 =>
      split at h
      swap
      · cases h
      next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨happ, rfl⟩, hks⟩, hrun⟩, hint⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨j0, hz, hT0⟩ := chainFn_sound hO hS hcalls hA hvars hbs hvs hT hAns n a.z a.s.name _ Gs0 h1
        fun x hx => hG x (List.mem_append_left _ hx)
      obtain ⟨has, hac, hcall⟩ := hA a haA
      rcases hcall with ⟨x, hx, hxt⟩ | hcall
      · exact (hG x (List.mem_append_right _ hx) hxt).elim
      obtain ⟨gg, hgg⟩ := hAns _ _ h2
      obtain ⟨vs1, v, hv, hmv⟩ := app_called hS hcalls has hac hcall happ hint hgg hz
      obtain ⟨us, u, -, hvks, -, hty⟩ := hT0 ks _ h2 hrun vs1 gg v hgg hv
      obtain ⟨-, j', rfl, hT'⟩ := hty (scalarKs_vks hO hks hvks).2
      exact ⟨j', by rw [← haz, hmv]; rfl, hT'⟩

omit [FunTyping] in
/-- The value of a call of a refined scalar result: what `scalarVal` gives. -/
theorem trV_scalar {D : List Data} {k : LK} (hk : scalarKind k = true) {K : CMap} {C : Codes} {CT : DCodes}
    {u v : Value} (h : VK K C k u v CT) : ScalarV u ∧ v = u ∧ trV D v = scalarVal u := by
  cases k <;> simp only [scalarKind, reduceCtorEq] at hk <;> simp only [VK] at h <;>
    obtain ⟨⟨_, rfl⟩, rfl⟩ := h <;> exact ⟨trivial, rfl, rfl⟩

/-- **The clauses of the refined results of the applications hold**, where the answers of the
dispatchers at the codes of the variables are typed as the input says. -/
theorem refAppX_hold (hO : O.Sound) (hTW : O.Answered) (hty : Inox.Extend.LogosTyping) (hw : model_wf M)
    (hS : SigOk (dataOf r) (sigsR r)) (hcalls : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hvars : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs) M)
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs)
    (hvs : List.Forall₂ (HasV (dataOf r)) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hT : ∀ x y g T j, L.ctx R x = some (.Variable y, .code g) → R.vars.lookup x = some T →
      lookup_var bs y = .Ok (.IntV j) → AnswersAt O R.program (L.sig R) C Cd CT E (fun g ks k => L.runsB R g ks k = true) G g (R.tyOf x T) j)
    (hAns : ∀ g p, (L.sig R).apps g = some p → ∃ gg, G g = some gg) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    ∀ c ∈ refAppX R r L J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨a, haA, hc⟩ := List.mem_filterMap.mp hc
  have hA := appTermsOf_ok hty hw hJ
  unfold refAppClause at hc
  split at hc
  · cases hc
  next happ =>
  split at hc
  swap
  · cases hc
  next g Ts y B p Gs ks k h1 h2 =>
  split at hc
  swap
  · cases hc
  next hcd =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcd
  obtain ⟨⟨⟨⟨rfl, hks⟩, hk⟩, hrun⟩, hint⟩ := hcd
  obtain ⟨s0, hs0, hc⟩ := Option.bind_eq_some_iff.mp hc
  split at hc
  swap
  · cases hc
  next htc =>
  cases hc
  refine orAll_true hty hw htc ?_
  by_cases hG : ∃ x ∈ Gs ++ a.G, __smtx_model_eval M x = .Boolean true
  · exact .inl hG
  refine .inr ?_
  have hG' : ∀ x ∈ Gs ++ a.G, __smtx_model_eval M x ≠ .Boolean true := fun x hx h => hG ⟨x, hx, h⟩
  obtain ⟨j, hz, hTa⟩ := chainFn_sound hO hS hcalls hA hvars hbs hvs hT hAns _ a.z a.s.name _ Gs h1
    fun x hx => hG' x (List.mem_append_left _ hx)
  obtain ⟨has, hac, hcall⟩ := hA a haA
  rcases hcall with ⟨x, hx, hxt⟩ | hcall
  · exact (hG' x (List.mem_append_right _ hx) hxt).elim
  obtain ⟨gg, hgg⟩ := hAns _ _ h2
  have happ' : a.s.app = false := by simpa using happ
  obtain ⟨vs1, v, hv, hmv⟩ := app_called hS hcalls has hac hcall happ' hint hgg hz
  obtain ⟨us, u, -, hvks, hvk, hty'⟩ := hTa ks k h2 hrun vs1 gg v hgg hv
  obtain ⟨hut, -⟩ := hty' (scalarKs_vks hO hks hvks).2
  obtain ⟨hu, -, hvu⟩ := trV_scalar (D := dataOf r) hk hvk
  -- the predicate holds of the result
  obtain ⟨tps, rest⟩ := E
  have hwfT := hTW.wf (q := .has_type R.program (.Env tps rest) u (.RefinementType y B p)) hut
  rw [(hTW.so hO).has_type _ _ _ _ hwfT] at hut
  simp only [Bool.and_eq_true] at hut
  have hholds := hut.2
  have hwfH := hTW.wf (q := .holds R.program (env_bind (.Env tps rest) y u) p) hholds
  rw [(hTW.so hO).holds _ _ _ hwfH] at hholds
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hholds
  obtain ⟨fuel, w, hew, hvh⟩ := hholds
  obtain ⟨hwS, hms⟩ := scalarSmt_eval hu (hmv.trans hvu) p hs0 hew
  rw [hms]
  cases w <;> simp_all [ScalarV, scalarVal, value_holds]

end

/-- **The answers of the dispatchers at the codes of typed function values are typed**, at any depth,
where the answers at a code are lowerings of the results of the function values of the code on arguments
lowered to those of the call. -/
theorem typedAt_of [ByResults] {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
    {E : Env} {ok : Id → List LK → LK → Prop} {G : Graph} (hO : O.Sound) (hTW : O.Answered)
    (hruns : ∀ g ks k, S.apps g = some (ks, k) → ok g ks k → ∀ j w, TakesCode CT C Cd g j w →
      ∀ gg, G g = some gg → ∀ vs' a, gg (.IntV j :: vs') = .Ok a →
        ∃ us u m, Has S.kinds Cd (.tuple ks) (.TupleV us) ∧ VKs S.cmap C ks us vs' CT ∧
          Has S.kinds Cd k u ∧ VK S.cmap C k u a CT ∧ fapply noGraph O Ps m w us = .Ok u) :
    ∀ (T : Ty) (g : Id) (j : Int) (w : Value), TakesCode CT C Cd g j w →
      O.has_type Ps E w T = true → AnswersAt O Ps S C Cd CT E ok G g T j
  | .FunctionType Ts U, g, j, w, hw, hwT => by
    intro ks k hg hok vs' gg r' hgg hr
    obtain ⟨us, u, m, h1, h2, h3, h4, h5⟩ := hruns g ks k hg hok j w hw gg hgg vs' r' hr
    refine ⟨us, u, h1, h2, h4, fun hty => ?_⟩
    have hu : O.has_type Ps E u U = true :=
      Inox.Joined.apply_has_type_tw hO hTW hwT hty (Inox.Truth.fapply_sound_guarded hO hTW h5)
    refine ⟨hu, ?_⟩
    cases k with
    | code g' =>
      cases h3 with
      | code hc =>
      simp only [VK] at h4
      cases h4 with
      | mk hj hb =>
      exact ⟨_, rfl, typedAt_of hO hTW hruns U g' _ _ ⟨hc, _, hj, hb⟩ hu⟩
    | _ => trivial
  | .IntegerType, _, _, _, _, _ => trivial
  | .BooleanType, _, _, _, _, _ => trivial
  | .UnitType, _, _, _, _, _ => trivial
  | .CharType, _, _, _, _, _ => trivial
  | .RealType, _, _, _, _, _ => trivial
  | .StringType, _, _, _, _, _ => trivial
  | .BVType _ _, _, _, _, _, _ => trivial
  | .FPType _ _, _, _, _, _, _ => trivial
  | .RoundingModeType, _, _, _, _, _ => trivial
  | .TypeParameter _, _, _, _, _, _ => trivial
  | .TupleType _, _, _, _, _, _ => trivial
  | .SetType _, _, _, _, _, _ => trivial
  | .BagType _, _, _, _, _, _ => trivial
  | .MapType _ _, _, _, _, _, _ => trivial
  | .ADTType _ _, _, _, _, _, _ => trivial
  | .RefinementType _ _ _, _, _, _, _, _ => trivial
  | .PropType, _, _, _, _, _ => trivial
  | .PiType _ _, _, _, _, _, _ => trivial
  | .SigmaType _ _, _, _, _, _, _ => trivial

end Inox.Certify
