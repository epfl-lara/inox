/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Linked
public import Inox.Joined.Foralls
public import Inox.Joined.TypeWitness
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
# The typed terms of the witnesses of quantifiers

Where the input negates a quantifier, variables of the query witness its parameters (`Link.ω`), and
they hold the lowerings of values of the types of the parameters. `witGroups` are these variables, for
each such quantifier, and for those whose witnesses have values where they hold too (`Link.instPs`), with those of the input: the type of a parameter may mention these, and the
parameters before it. `witGroup_typed` proves that they have values of their types where the witness of
the quantifier has.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered Inox.Joined Inox.Bridge

/-- The parameters of `ps` whose types mention neither themselves nor those after them, the last
first. -/
def scopedParams : List Param → List (Id × Ty)
  | [] => []
  | .Param x T :: ps => scopedParams ps ++
      if (fvT T).all fun z => z != x && !(param_ids ps).contains z then [(x, T)] else []

/-- The variables of the query that witness the parameters `ps` under `Γc`, and those of the
variables `xs` that the parameters don't shadow. -/
def witGroup (S : LSig) (Γc : Id → Option (Expr × LK)) (cg : Wits) (ω : List (Id × Id))
    (Γ xs : List (Id × Ty)) (ps : List Param) : List QVar × List QVar :=
  if (param_ids ps).Nodup then
    (lowVars (wctxD S Γc cg ω ps) Γ (scopedParams ps),
      lowVars (wctxD S Γc cg ω ps) Γ
        (xs.filter fun p => (p.1 :: fvT p.2).all fun z => !(param_ids ps).contains z))
  else ([], [])

/-- The parameters of the quantifiers that the constraints of the input negate. -/
def negParams (R : InputRead) : List (List Param) :=
  R.final.flatMap fun q => (conjNegs 1000 q).filterMap fun
    | .Forall ps _ => some ps
    | _ => none

/-- The parameters of the quantifiers of the input whose witnesses have values of their types, whether the
quantifiers hold or not (`Link.instPs`). -/
def instParams (R : InputRead) (L : Link) : List (List Param) :=
  (Link.exs R).filterMap fun
    | .Forall ps _ => if L.instPs R ps then some ps else none
    | _ => none

/-- The variables of the query, of the types `Γ`, that witness the quantifiers that the input
negates, and those whose witnesses have values where they hold too. -/
def witGroups (R : InputRead) (L : Link) (Γ : List (Id × Ty)) : List (List QVar × List QVar) :=
  (negParams R ++ instParams R L).map (witGroup (L.sig R) (L.ctx R) (L.wits R) L.ω Γ (inputVars R))

theorem wctxD_congr {S S' : LSig} (h : (dataWit S, S.instOf) = (dataWit S', S'.instOf)) (Γc : Id → Option (Expr × LK))
    (cg : Wits) (ω : List (Id × Id)) (ps : List Param) :
    wctxD S Γc cg ω ps = wctxD S' Γc cg ω ps := by
  have hd : witInst S cg.dk = witInst S' cg.dk := by
    funext s tps
    simp only [witInst, dataWitI, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  simp only [wctxD, hd]

/-- What links that agree on the variables and on their witnesses give is the same. -/
theorem witGroups_congr {R : InputRead} {L L' : Link}
    (hd : (dataWit (L.sig R), (L.sig R).instOf) = (dataWit (L'.sig R), (L'.sig R).instOf))
    (hc : L.ctx R = L'.ctx R) (hg : L.wits R = L'.wits R)
    (hω : L.ω = L'.ω) {Γ : List (Id × Ty)} : witGroups R L Γ = witGroups R L' Γ := by
  have : witGroup (L.sig R) (L.ctx R) (L.wits R) L.ω Γ (inputVars R) =
      witGroup (L'.sig R) (L'.ctx R) (L'.wits R) L'.ω Γ (inputVars R) := by
    funext ps
    simp only [witGroup, wctxD_congr hd, hc, hg, hω]
  have hi : instParams R L = instParams R L' := by
    have hd : L.dfltOk R = L'.dfltOk R := by funext T; simp only [Link.dfltOk, hg]
    have hk : L.instKey R = L'.instKey R := by funext y T; simp only [Link.instKey, hd, hg, hω]
    have hp : L.instPs R = L'.instPs R := by funext ps; simp only [Link.instPs, hk, hg, hω]
    simp only [instParams, hp]
  simp only [witGroups, this, hi]

theorem lookup_append_env_none : ∀ {ids : List Id} {vs : List Value} {bs vars : List Binding} {z : Id},
    bind_all ids vs = .Ok bs → z ∉ ids → lookup_var (append_env bs vars) z = lookup_var vars z
  | [], [], _, _, _, hb, _ => by
    simp only [bind_all, Result.Ok.injEq] at hb; subst hb; rfl
  | [], _ :: _, _, _, _, hb, _ => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, hb, _ => by simp [bind_all] at hb
  | x :: ids, v :: vs, bs, vars, z, hb, hz => by
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      simp only [List.mem_cons, not_or] at hz
      simp only [append_env, lookup_var, hz.1, dite_false]
      exact lookup_append_env_none hb0 hz.2
    · cases hb
    · cases hb

/-- A binding of a variable that isn't one of `ids` may be before or after theirs. -/
theorem lookup_append_env_swap {ids : List Id} {vs : List Value} {bs vars : List Binding} {x : Id}
    {v : Value} (hb : bind_all ids vs = .Ok bs) (hx : x ∉ ids) (z : Id) :
    lookup_var (append_env bs (.Binding x v :: vars)) z =
      lookup_var (.Binding x v :: append_env bs vars) z := by
  induction ids generalizing vs bs with
  | nil =>
    cases vs with
    | nil => simp only [bind_all, Result.Ok.injEq] at hb; subst hb; rfl
    | cons => simp [bind_all] at hb
  | cons y ids ih =>
    cases vs with
    | nil => simp [bind_all] at hb
    | cons w vs =>
      rw [bind_all] at hb
      split at hb
      · next bs0 hb0 =>
        cases hb
        simp only [List.mem_cons, not_or] at hx
        have h := ih hb0 hx.2
        simp only [append_env, lookup_var] at h ⊢
        by_cases hzy : z = y
        · subst hzy
          simp [Ne.symm hx.1]
        · simp only [hzy, dite_false]; exact h
      · cases hb
      · cases hb

/-- Values of parameters are of the types of these in the environment that binds them all, where the
types don't mention the parameters after them. -/
theorem scopedParams_typed {O : Oracle} {P : Program} (hTW : O.TypingWF P) :
    ∀ {ps : List Param} {vs : List Value} {vars bs : List Binding},
      ParamsTyped O P (.Env [] vars) vs ps → bind_all (param_ids ps) vs = .Ok bs →
      (param_ids ps).Nodup → ∀ p ∈ scopedParams ps, ∃ v,
        lookup_var (append_env bs vars) p.1 = .Ok v ∧
          O.has_type P (.Env [] (append_env bs vars)) v p.2 = true
  | [], _, _, _, _, _, _, _, h => by cases h
  | .Param _ _ :: _, [], _, _, _, hb, _, _, _ => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, vars, bs, hp, hb, hnd, p, hm => by
    simp only [param_ids] at hb hnd
    rw [bind_all] at hb
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    split at hb
    · next bs0 hb0 =>
      cases hb
      simp only [ParamsTyped, env_bind] at hp
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨w, h1, h2⟩ := scopedParams_typed hTW hp.2 hb0 hnd p hm
        have hs := lookup_append_env_swap (vars := vars) (v := v) hb0 hx
        refine ⟨w, (hs p.1).symm.trans h1, ?_⟩
        rw [← h2]
        exact (has_type_agree hTW fun z _ => hs z).symm
      · split at hm
        · next hfv =>
          cases List.mem_singleton.mp hm
          refine ⟨v, by simp [append_env, lookup_var], ?_⟩
          rw [← hp.1]
          refine has_type_agree hTW fun z hz => ?_
          have := List.all_eq_true.mp hfv z hz
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at this
          simp only [append_env, lookup_var, this.1, dite_false]
          exact lookup_append_env_none hb0 this.2
        · cases hm
    · cases hb
    · cases hb

/-- The variables that witness the parameters of a quantifier have values of their types, where the
witness `vs` of the quantifier is of these types and the variables of the query have its values. -/
theorem witGroup_typed [FunTyping] {D : List Data} {G : Graph} {O : Oracle} {P Q : Program} {S : LSig}
    {C : Codes} {Cd : Vals} {CT : DCodes} {n : Int} {Γc : Id → Option (Expr × LK)}
    {cg : Wits} {ω : List (Id × Id)} {Γ xs : List (Id × Ty)} {vars bs' : List Binding}
    (hO : O.Sound) (hTW : O.TypingWF Q)
    (hCg : WitsOk O Q cg S.kinds Cd)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Q E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hEnv : EnvOk G O P S.cmap C S.kinds Cd n Γc (.Env [] vars) (.Env [] bs') CT)
    (hxs : ∀ p ∈ xs, ∃ v, lookup_var vars p.1 = .Ok v ∧ O.has_type Q (.Env [] vars) v p.2 = true)
    (hV : ∀ q A, Γ.lookup q = some A → ∃ w, lookup_var bs' q = .Ok w ∧ HasV D w A)
    {ps : List Param} {vs : List Value} (hp : O.params_have_types Q (.Env [] vars) vs ps = true)
    (hW : ∀ p ∈ named cg ω ps vs, WitL S.cmap C (.Env [] bs') p cg ω CT (witInst S cg.dk))
    (hK : KeysIn CT cg (keysOf cg ω ps)) :
    ∃ E, QVarsTyped D O Q S.cmap C CT Γ E (.Env [] bs')
      ((witGroup S Γc cg ω Γ xs ps).1 ++ (witGroup S Γc cg ω Γ xs ps).2) := by
  unfold witGroup
  split
  swap
  · exact ⟨[], fun _ h => by cases h⟩
  next hnd =>
  have hpt := (params_have_types_iff hO hTW).mp hp
  obtain ⟨bs, hb⟩ : ∃ bs, bind_all (param_ids ps) vs = .Ok bs := bind_all_of_paramsTyped hpt
  have hE := envOk_wctxD hO hTW hCg hDK rfl hEnv hp hb hW (fnKeys_of hK)
  refine ⟨append_env bs vars, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact qVarsTyped_low hE (scopedParams_typed hTW hpt hb hnd) hV c hc
  · refine qVarsTyped_low hE (fun p hp => ?_) hV c hc
    obtain ⟨hm, hfv⟩ := List.mem_filter.mp hp
    have hl : ∀ z ∈ p.1 :: fvT p.2, lookup_var (append_env bs vars) z = lookup_var vars z :=
      fun z hz => lookup_append_env_none hb (by simpa using List.all_eq_true.mp hfv z hz)
    obtain ⟨v, h1, h2⟩ := hxs p hm
    refine ⟨v, (hl _ List.mem_cons_self).trans h1, ?_⟩
    rw [← h2]
    exact has_type_agree hTW fun z hz => hl z (List.mem_cons_of_mem _ hz)

end Inox.TypedTerms
