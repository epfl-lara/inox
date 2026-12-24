/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InlineCalls
public import Inox.Joined.SplitProp
public import Inox.Joined.UnfoldStep
public import Inox.PairTrans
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
# Unfolding calls of propositions

A proposition may call a function whose body is a proposition, at type arguments. Its closures keep the
type arguments apart from the body, so the value of the call is not that of the body at the type
arguments, but both hold and fail alike (`unfoldTruth_keeps`, `unfoldTruth_back`), since they match
(`pair_expr`). So do propositions that differ in the names of the variables that they bind, and in
names that lets give to variables (`alphaLets_truth`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Equivalent Inox.QEquiv

/-- The variable that the names `ρ` stand for. -/
def nameOf (ρ : List (Id × Id)) (x : Id) : Id := (ρ.lookup x).getD x

/-- Whether `t'` is `t` up to the names of the variables that they bind, and up to the lets of variables
around `t`, whose names are in `ρ`. -/
def alphaLets (ρ : List (Id × Id)) (t t' : Expr) : Bool :=
  (match Inox.Alpha.pairE 1000 [] t t' with
    | some prs => prs.all fun | .IdPair x y => nameOf ρ x == y
    | none => false) ||
  match t with
  | .Let x (.Variable y) e => alphaLets ((x, nameOf ρ y) :: ρ) e t'
  | _ => false

/-- The call `t` as the body of its function, at the type arguments and under lets of the parameters. -/
def unfoldAt (fns : List FunDef) (t : Expr) : Option Expr :=
  match t with
  | .FunctionInvocation f tps args =>
    match lookup_fun fns f with
    | .Ok (.FunDef _ tparams ids _ _ body) =>
      let q := Inox.TypeSubst.esubst (fun a => (tparams.zip tps).lookup a) body
      if (tps.all fun T => match Inox.Alpha.pairT 1000 [] T T with | some [] => true | _ => false) &&
          argsApart ids args && (fvE q).all (fun x => ids.contains x) then some (letArgs ids args q)
      else none
    | _ => none
  | _ => none

section
variable {O : Oracle} {P : Program}

/-- Expressions that match hold or fail alike, whichever of the two the match reads first. -/
theorem ftruth_match_back (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P) {ta tb : List TypeBinding}
    {bs : List Binding} {p q : Expr} {prs : List IdPair} (h : pair_expr ta tb [] p q = some prs)
    (hd : ∀ x y, IdPair.IdPair x y ∈ prs → x = y) {n : Int} {r : Bool}
    (hq : ftruth noGraph O P n (.Env tb bs) q = .Ok r) : ∃ m, ftruth noGraph O P m (.Env ta bs) p = .Ok r := by
  obtain ⟨prs', hp, hs⟩ := Inox.PairTrans.sw_expr [] p q prs h
  refine ftruth_match hO hR hTW ⟨_, _, _, _, [], rfl, rfl, prs', hp, ?_⟩ hq
  intro x y qs hq hm
  rw [pair_var] at hq
  cases hq
  obtain rfl := hd _ _ (hs x y (hm _ (List.mem_singleton.mpr rfl)))
  exact Equivalent.lookup_refl _ _ fun v _ => Equivalent.eqv_refl v

/-- Propositions that match up to the lets of variables hold or fail alike. -/
theorem alphaLets_truth (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P) {vs : List Binding} {t' : Expr}
    {r : Bool} : ∀ (t : Expr) (ρ : List (Id × Id)) (bs : List Binding) (n : Int),
      alphaLets ρ t t' = true → (∀ x, lookup_var bs x = lookup_var vs (nameOf ρ x)) →
      ftruth noGraph O P n (.Env [] bs) t = .Ok r → ∃ m, ftruth noGraph O P m (.Env [] vs) t' = .Ok r
  | t, ρ, bs, n, h, hb, ht => by
    unfold alphaLets at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · split at h
      · next prs hprs =>
        refine ftruth_match hO hR hTW ⟨[], [], bs, vs, [], rfl, rfl, prs,
          (Inox.Alpha.pair_ok 1000).1 _ _ _ _ hprs, ?_⟩ ht
        intro x y qs hq hm
        rw [pair_var] at hq
        cases hq
        have := List.all_eq_true.mp h _ (hm _ (List.mem_singleton.mpr rfl))
        obtain rfl : nameOf ρ x = y := by simpa using this
        have := Equivalent.lookup_refl vs (nameOf ρ x) fun v _ => Equivalent.eqv_refl v
        rw [lookup_eq] at this ⊢
        rw [hb x]
        exact this
      · cases h
    · split at h
      · next x y e _ =>
        cases hy : lookup_var bs y with
        | Ok w =>
          obtain ⟨m, hm⟩ := truth_val hO (E' := .Env [] (.Binding x w :: bs)) (t' := e)
            (fun v hv => ⟨n, by simpa only [fevalA, env_vars, hy, env_bind] using hv⟩) ht
          refine alphaLets_truth hO hR hTW e _ _ m h (fun z => ?_) hm
          by_cases hz : z = x
          · subst hz
            simp only [nameOf, List.lookup_cons, BEq.rfl, Option.getD_some, lookup_var, dite_true]
            rw [← hy]; exact hb y
          · simp only [nameOf, List.lookup_cons, show (z == x) = false by simpa using hz, lookup_var, hz,
              dite_false]
            exact hb z
        | Stuck =>
          obtain ⟨v, hv, -⟩ := valT_of_truth ht
          simp [fevalA, env_vars, hy] at hv
        | OutOfFuel =>
          obtain ⟨v, hv, -⟩ := valT_of_truth ht
          simp [fevalA, env_vars, hy] at hv
      · cases h

/-- What `unfoldAt` has read. -/
theorem unfoldAt_spec {t q' : Expr} (h : unfoldAt (pFs P) t = some q') :
    ∃ f tps args g tparams ids pts U body q, t = .FunctionInvocation f tps args ∧
      lookup_fun (pFs P) f = .Ok (.FunDef g tparams ids pts U body) ∧ q' = letArgs ids args q ∧
      argsApart ids args = true ∧ ((fvE q).all fun x => ids.contains x) = true ∧
      ∃ prs, pair_expr (bind_types tparams tps []) [] [] body q = some prs ∧
        ∀ x y, IdPair.IdPair x y ∈ prs → x = y := by
  unfold unfoldAt at h
  split at h
  · next f tps args =>
    split at h
    · next g tparams ids pts U body hf =>
      dsimp only at h
      split at h
      · next hc =>
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        obtain ⟨⟨hc, ha⟩, hb⟩ := hc
        cases h
        refine ⟨f, tps, args, g, tparams, ids, pts, U, body, _, rfl, hf, rfl, ha, hb, ?_⟩
        have hc' : ∀ U ∈ tps, pair_type [] [] [] U U = some [] := fun U hU => by
          have := List.all_eq_true.mp hc U hU
          split at this
          · next hp => exact (Inox.Alpha.pair_ok 1000).2 _ _ _ _ hp
          · cases this
        have hS := Inox.TypeSubst.tsub_of_erc
          (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps hc')
        rw [show Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) =
          fun a => (tparams.zip tps).lookup a from
            funext (Inox.TypeSubst.bindS_bind_types_lookup tparams tps)] at hS
        obtain ⟨prs, hx, dx⟩ := Equivalent.refl_expr (Equivalent.TEq.self (bind_types tparams tps []))
          Equivalent.Diag.nil body
        exact ⟨prs, (Inox.TypeSubst.pair_esubst hS [] body).trans hx, dx⟩
      · cases h
    · cases h
  · cases h

/-- A call holds or fails as the body of its function does. -/
theorem unfoldAt_keeps (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P) {t q' : Expr}
    (h : unfoldAt (pFs P) t = some q') {vs : List Binding} {n : Int} {r : Bool}
    (ht : ftruth noGraph O P n (.Env [] vs) t = .Ok r) :
    ∃ m, ftruth noGraph O P m (.Env [] vs) q' = .Ok r := by
  obtain ⟨f, tps, args, g, tparams, ids, pts, U, body, q, rfl, hf, rfl, ha, hb, prs, hp, hd⟩ := unfoldAt_spec h
  obtain ⟨v, hv, hr⟩ := valT_of_truth ht
  have hbody : ∃ xs bs k, feval_list noGraph O P n (.Env [] vs) args = .Ok xs ∧ bind_all ids xs = .Ok bs ∧
      feval noGraph O P k (.Env (bind_types tparams tps []) bs) body = .Ok v := by
    simp only [fevalA] at hv
    split at hv
    · next xs hxs =>
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      simp only [pFs] at hf
      simp only [env_types] at hv
      unfold fcallA at hv
      split at hv
      · cases hv
      · simp only [hf] at hv
        split at hv
        · next bs hbs => exact ⟨xs, bs, _, hxs, hbs, hv⟩
        · cases hv
        · cases hv
    · cases hv
    · cases hv
  obtain ⟨xs, bs, k, hxs, hbs, hk⟩ := hbody
  obtain ⟨m, hm⟩ := truth_of_valT hO hk hr
  obtain ⟨m1, hm1⟩ := ftruth_match hO hR hTW (e2 := .Env [] bs) ⟨_, _, _, _, [], rfl, rfl, prs, hp,
    fun x y qs hq hm => by
      rw [pair_var] at hq
      cases hq
      obtain rfl := hd x y (hm _ (List.mem_singleton.mpr rfl))
      exact Equivalent.lookup_refl _ _ fun v _ => Equivalent.eqv_refl v⟩ hm
  refine truth_val hO (fun w hw => ⟨max n m1, ?_⟩) hm1
  have hl := letArgs_eval (O := O) (P := P) (k := max n m1) (tys := []) (vs := vs) (b := q) (vs' := vs) ha
    fun _ _ _ _ => rfl
  have hs : Le (feval_list noGraph O P n (.Env [] vs) args)
      (feval_list noGraph O P (max n m1) (.Env [] vs) args) :=
    Inox.FMono.le_list fun e _ => Inox.FMono.feval_mono_all hO (Int.le_max_left _ _) e _
  rw [hs.ok hxs] at hl
  obtain ⟨bs', vs'', hbs', hz, hl⟩ := hl
  rw [hbs] at hbs'
  cases hbs'
  rw [hl, unfold_env hbs hz hb]
  exact (Inox.FMono.feval_mono_all hO (Int.le_max_right _ _) _ _).ok hw

/-- The body of a function holds or fails as the call does. -/
theorem unfoldAt_back (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P) {t q' : Expr}
    (h : unfoldAt (pFs P) t = some q') {vs : List Binding} {n : Int} {r : Bool}
    (ht : ftruth noGraph O P n (.Env [] vs) q' = .Ok r) :
    ∃ m, ftruth noGraph O P m (.Env [] vs) t = .Ok r := by
  obtain ⟨f, tps, args, g, tparams, ids, pts, U, body, q, rfl, hf, rfl, ha, hb, prs, hp, hd⟩ := unfoldAt_spec h
  obtain ⟨v, hv, hr⟩ := valT_of_truth ht
  have hl := letArgs_eval (O := O) (P := P) (k := n) (tys := []) (vs := vs) (b := q) (vs' := vs) ha
    fun _ _ _ _ => rfl
  cases hxs : feval_list noGraph O P n (.Env [] vs) args with
  | Stuck => rw [hxs] at hl; rw [hl] at hv; cases hv
  | OutOfFuel => rw [hxs] at hl; rw [hl] at hv; cases hv
  | Ok xs =>
    rw [hxs] at hl
    obtain ⟨bs, vs'', hbs, hz, hl⟩ := hl
    rw [hl, unfold_env hbs hz hb] at hv
    obtain ⟨m, hm⟩ := truth_of_valT hO hv hr
    obtain ⟨m1, hm1⟩ := ftruth_match_back hO hR hTW hp hd hm
    refine truth_val hO (fun w hw => ⟨max (max n m1) 0 + 1, ?_⟩) hm1
    have hs : Le (feval_list noGraph O P n (.Env [] vs) args)
        (feval_list noGraph O P (max (max n m1) 0 + 1) (.Env [] vs) args) :=
      Inox.FMono.le_list fun e _ => Inox.FMono.feval_mono_all hO (by omega) e _
    simp only [fevalA, hs.ok hxs]
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    simp only [pFs] at hf
    simp only [env_types]
    unfold fcallA
    split
    · omega
    · simp only [hf, hbs, Int.add_sub_cancel]
      exact (Inox.FMono.feval_mono_all hO (by omega) _ _).ok hw

end

/-- Whether `t` and `t'` match, or one does with what the other unfolds to: up to the names of variables
and to lets of variables around `t`. -/
def matchCheck (fns : List FunDef) (t t' : Expr) : Bool :=
  alphaLets [] t t' || ((unfoldAt fns t).any fun q => alphaLets [] q t') ||
    (unfoldAt fns t').any fun q => alphaLets [] t q

/-- The result of `matchCheck` holds and fails where the proposition does. -/
theorem matchCheck_truth {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P)
    {t t' : Expr} (h : matchCheck (pFs P) t t' = true) {vs : List Binding} {n : Int} {r : Bool}
    (ht : ftruth noGraph O P n (.Env [] vs) t = .Ok r) : ∃ m, ftruth noGraph O P m (.Env [] vs) t' = .Ok r := by
  simp only [matchCheck, Bool.or_eq_true, Option.any_eq_true] at h
  rcases h with (h | ⟨q, hq, h⟩) | ⟨q, hq, h⟩
  · exact alphaLets_truth hO hR hTW _ _ _ _ h (fun _ => rfl) ht
  · obtain ⟨m, hm⟩ := unfoldAt_keeps hO hR hTW hq ht
    exact alphaLets_truth hO hR hTW _ _ _ _ h (fun _ => rfl) hm
  · obtain ⟨m, hm⟩ := alphaLets_truth hO hR hTW _ _ _ _ h (fun _ => rfl) ht
    exact unfoldAt_back hO hR hTW hq hm

end Inox.Joined
