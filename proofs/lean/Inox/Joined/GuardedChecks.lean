/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.Joined.GuardedBodies
public import Inox.Joined.GTCombine
public import Inox.CheckEquiv
public import Inox.Typing
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The closures of bodies that check the refinements of their results type check

Where the closure of a body type checks, so does that of `guardWrap` of the body and a predicate on
the result and the parameters, with the instances of both together (`value_checks_guardWrap`), and so
does the closure that checks another refinement (`value_checks_guardSwap`): the
guard binds variables to the parameters and has the type of the body (`type_of_guardWrap`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- A decision that holds, whatever its instance. -/
theorem dtrue {p : Prop} {d : Decidable p} (h : @decide p d = true) : p := @of_decide_eq_true p d h

/-- A proposition that holds is decided true, whatever the instance. -/
theorem tdec {p : Prop} {d : Decidable p} (h : p) : @decide p d = true := @decide_eq_true p d h

theorem ctx_bound_nil : ∀ {ctx : List Param}, ctx_bound ctx [] = true → ctx = []
  | [], _ => rfl
  | .Param _ _ :: _, h => by simp [ctx_bound, lookup_var] at h

/-- What the check of a closure without captured variables says of its body. -/
theorem vc_closure_typed {O : Oracle} {P : Program} {g : List Inst} {L : List LambdaEntry} {ts : List Ty}
    {U : Ty} {cps : List Param} {b : Expr}
    (h : value_checks O P g L (.FunctionType ts U) (.ClosureV cps b (.Env [] [])) = true) :
    erase_all (subst_types [] (param_types cps)) = erase_all ts ∧
      is_type (erase U) (type_of P g [] (zip_params (param_ids cps) (erase_all (subst_types [] (param_types cps)))) b) = true := by
  rw [value_checks] at h
  simp only [env_subst, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨dtrue h1, ?_⟩
  have happ : ∀ l : List Param, append_params l [] = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [append_params, ih]
  rcases h2 with ⟨-, h2⟩ | h2 <;> obtain ⟨ctx, hc⟩ := dtrue h2
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hb, -⟩, -⟩, -⟩, ht⟩ := hc
    rw [ctx_bound_nil hb, happ] at ht
    exact ht
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨-, ⟨hb, -⟩, -⟩, ht⟩ := hc
    rw [ctx_bound_nil hb, happ] at ht
    exact ht

theorem zip_params_zipWith : ∀ (xs : List Id) (ts : List Ty), zip_params xs ts = List.zipWith Param.Param xs ts
  | [], _ => by simp [zip_params]
  | _ :: _, [] => by simp [zip_params]
  | x :: xs, t :: ts => by simp [zip_params, zip_params_zipWith xs ts]

theorem varsCtx_eq : ∀ (xs : List Id) (ts : List Ty) (ctx : List Param),
    varsCtx xs ts ctx = (zip_params xs (erase_all ts)).reverse ++ ctx
  | [], _, _ => by simp [varsCtx, zip_params]
  | _ :: _, [], _ => by simp [varsCtx, zip_params, erase_all]
  | x :: xs, t :: ts, ctx => by
    simp only [varsCtx, varsCtx_eq xs ts, erase_all, zip_params, List.reverse_cons, List.append_assoc]
    rfl

theorem gw_erase_all_map : ∀ ts : List Ty, erase_all ts = ts.map erase
  | [] => rfl
  | t :: ts => by simp [erase_all, gw_erase_all_map ts]

theorem erase_all_reverse (ts : List Ty) : erase_all ts.reverse = (erase_all ts).reverse := by
  rw [gw_erase_all_map, List.map_reverse, gw_erase_all_map]

theorem varsCtx_reverse {xs : List Id} {ts : List Ty} (h : xs.length = ts.length) (ctx : List Param) :
    varsCtx xs.reverse ts.reverse ctx = zip_params xs (erase_all ts) ++ ctx := by
  rw [varsCtx_eq, erase_all_reverse, zip_params_zipWith, zip_params_zipWith,
    ← List.reverse_zipWith (by rw [gw_erase_all_map, List.length_map, h]), List.reverse_reverse]

theorem gw_ctx_type_append (x : Id) : ∀ (l r : List Param), ctx_type (l ++ r) x = (ctx_type l x).or (ctx_type r x)
  | [], _ => by simp [ctx_type]
  | .Param y t :: l, r => by
    by_cases h : x = y
    · simp [ctx_type, h]
    · simp [ctx_type, h, gw_ctx_type_append x l r]

theorem ctx_type_zip_not {x : Id} : ∀ {xs : List Id} {ts : List Ty}, x ∉ xs → ctx_type (zip_params xs ts) x = none
  | [], _, _ => by simp [zip_params, ctx_type]
  | _ :: _, [], _ => by simp [zip_params, ctx_type]
  | y :: xs, t :: ts, h => by
    simp only [List.mem_cons, not_or] at h
    simp [zip_params, ctx_type, h.1, ctx_type_zip_not h.2]

theorem append_params_eq : ∀ (l r : List Param), append_params l r = l ++ r
  | [], _ => rfl
  | a :: l, r => by simp [append_params, append_params_eq l r]

theorem gw_ctx_type_zip_mem {x : Id} : ∀ {xs : List Id} {ts : List Ty}, x ∈ xs → xs.length = ts.length →
    ∃ t, ctx_type (zip_params xs ts) x = some t
  | [], _, h, _ => by simp at h
  | _ :: _, [], _, h => by simp at h
  | y :: xs, t :: ts, h, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    by_cases e : x = y
    · exact ⟨t, by simp [zip_params, ctx_type, e]⟩
    · obtain ⟨t', ht⟩ := gw_ctx_type_zip_mem ((List.mem_cons.1 h).resolve_left e) hl
      exact ⟨t', by simp [zip_params, ctx_type, e, ht]⟩

theorem ctx_types_zip : ∀ {qs : List Id} {ts : List Ty}, qs.Nodup → qs.length = ts.length →
    qs.map (ctx_type (zip_params qs ts)) = ts.map some
  | [], [], _, _ => rfl
  | q :: qs, t :: ts, hn, hl => by
    simp only [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.map_cons, zip_params, List.cons.injEq]
    refine ⟨by simp [ctx_type], ?_⟩
    rw [← ctx_types_zip hn.2 hl]
    exact List.map_congr_left fun z hz => ctx_type_cons_ne fun e => hn.1 (e ▸ hz)
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem gw_is_type_some {u : Ty} {o : Option Ty} (h : is_type u o = true) : o = some u := by
  cases o <;> simp_all [is_type]

theorem pure_letVars (ss : List ADTSort) (e : Expr) : ∀ (xs zs : List Id),
    pure_expr ss (letVars xs zs e) = pure_expr ss e
  | x :: xs, z :: zs => by simp [letVars, pure_expr, pure_letVars ss e xs zs]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem pure_guardWrap (ss : List ADTSort) (ps qs xs : List Id) (y y0 : Id) (b p : Expr) :
    pure_expr ss (guardWrap ps qs xs y y0 b p) = (pure_expr ss b && pure_expr ss p) := by
  simp [guardWrap, guardBody, pure_expr, pure_letVars]

theorem reads_declared_of {ss : List ADTSort} {e : Expr} : ∀ {ps : List Param},
    (∀ t ∈ param_types ps, declared_type ss t = true) → reads_declared ss ps e = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at h
    simp [reads_declared, h.1, reads_declared_of h.2]

theorem length_param_ids_types : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, length_param_ids_types ps]

/-- **The closure of a body that checks the refinement of its result type checks** where the closure of
the body does, and the refinement is a predicate on the result and the parameters `xs`, with
instances that the program accepts. -/
theorem value_checks_guardWrap {O : Oracle} (hO : O.SoundRest) {P : Program} {g g0 : List Inst}
    {L : List LambdaEntry} {ts : List Ty} {U : Ty} {cps0 cps : List Param} {ps qs xs : List Id} {y y0 : Id}
    {b p : Expr}
    (hc : value_checks O P g L (.FunctionType ts U) (.ClosureV cps0 b (.Env [] [])) = true)
    (hg : instances_ok P g g = true) (hf : FunsOk P g) (hg0 : instances_ok P g0 g0 = true)
    (hps : param_ids cps0 = ps) (hqs : param_ids cps = qs)
    (hts : param_types cps = param_types cps0)
    (hq : qs.Nodup) (hpl : ps.length = qs.length) (hxl : xs.length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hqb : ∀ x ∈ qs, occurs_free x b = false)
    (hp : is_type .BooleanType (type_of P g0 [] (.Param y (erase U) ::
      zip_params xs (erase_all (subst_types [] (param_types cps)))) p) = true)
    (hfv : ∀ z, occurs_free z p = true → z = y ∨ z ∈ xs)
    (hpb : pure_expr (program_sorts P) b = true) (hpp : pure_expr (program_sorts P) p = true)
    (hd : ∀ t ∈ param_types cps, declared_type (program_sorts P) t = true) :
    value_checks O P (g ++ g0) L (.FunctionType ts U)
      (.ClosureV cps (guardWrap ps qs xs y y0 b p) (.Env [] [])) = true := by
  obtain ⟨hts0, hty⟩ := vc_closure_typed hc
  rw [hps, ← hts] at hty
  rw [← hts] at hts0
  have A1 : InstAgree (instL g) (instL (g ++ g0)) := by rw [instL_append]; exact instAgree_append _ _
  have A2 : InstAgree (instL g0) (instL (g ++ g0)) := instAgree_shadow hg hg0 hf
  have hl : qs.length = (erase_all (subst_types [] (param_types cps))).length := by
    rw [← hqs, length_param_ids_types, gw_erase_all_map, List.length_map, Inox.QEquiv.subst_types_length]
  generalize hpts : erase_all (subst_types [] (param_types cps)) = pts at hl hty hts0 hp
  have hpe : erase_all pts = pts := by rw [← hpts, erase_all_erase_all]
  -- the body, in the context of the guard
  have hb : type_of P (g ++ g0) [] (varsCtx ps.reverse pts.reverse (zip_params qs pts)) b = some (erase U) := by
    rw [varsCtx_reverse (hpl.trans hl), hpe]
    refine type_of_mono A1 ?_
    rw [← gw_is_type_some hty]
    refine Inox.QEquiv.type_of_ctx_congr (P := P) (gt := g) hO [] b _ _ fun x hx => ?_
    have hxq : x ∉ qs := fun hm => by rw [hqb x hm] at hx; cases hx
    rw [gw_ctx_type_append, ctx_type_zip_not hxq]
    cases ctx_type (zip_params ps pts) x <;> rfl
  -- the refinement, in the context of the guard
  have hpr : is_type .BooleanType (type_of P (g ++ g0) []
      (.Param y (erase (erase U)) :: varsCtx xs.reverse pts.reverse (.Param y0 (erase U) :: zip_params qs pts)) p) = true := by
    rw [varsCtx_reverse (hxl.trans hl), hpe, erase_erase]
    cases ht : type_of P g0 [] (.Param y (erase U) :: zip_params xs pts) p with
    | none => rw [ht] at hp; cases hp
    | some T =>
      rw [ht] at hp
      rw [type_of_mono A2 (Eq.trans (Inox.QEquiv.type_of_ctx_congr (P := P) (gt := g0) hO [] p _ _ fun x hx => ?_) ht)]
      · exact hp
      · by_cases e : x = y
        · simp [ctx_type, e]
        · rw [ctx_type_cons_ne e, ctx_type_cons_ne e, gw_ctx_type_append]
          obtain ⟨t, ht'⟩ := gw_ctx_type_zip_mem ((hfv x hx).resolve_left e) (hxl.trans hl)
          rw [ht']; rfl
  have hk := ctx_types_zip hq hl
  have hgw := type_of_guardWrap hpl hxl hk hpq hxq hy0 hy0x hb hpr
  rw [erase_erase, erase_erase] at hgw
  rw [value_checks]
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨tdec ?_, .inl ⟨⟨⟨?_, reads_declared_of hd⟩, rfl⟩, tdec ⟨[], ?_⟩⟩⟩
  · show erase_all (subst_types [] _) = _
    rw [hpts]; exact hts0
  · rw [pure_guardWrap, hpb, hpp]; rfl
  · show (ctx_bound [] [] && ctx_covers [] [] _ && declared_params _ [] && captured_typed O P (g ++ g0) L [] [] [] &&
      is_type (erase U) (type_of P (g ++ g0) [] (append_params (zip_params (param_ids cps)
        (erase_all (subst_types [] (param_types cps)))) []) _)) = true
    rw [hpts, append_params_eq, List.append_nil, hqs, hgw]
    simp [ctx_bound, ctx_covers, declared_params, captured_typed, is_type]
/-- The refinement that a body checks is a predicate where the body has a type. -/
theorem type_of_guardBody_inv {P : Program} {gt : List Inst} {sub ctx : List Param} {y y0 : Id} {p : Expr}
    {U T : Ty} (hU : ctx_type ctx y0 = some U)
    (h : type_of P gt sub ctx (guardBody y (.Variable y0) p) = some T) :
    is_type .BooleanType (type_of P gt sub (.Param y (erase U) :: ctx) p) = true := by
  have hv : ∀ c x, type_of P gt sub c (.Variable x) = erase_type (ctx_type c x) := fun c x => by rw [type_of]
  rw [guardBody, type_of, hv, hU] at h
  simp only [erase_type] at h
  rw [type_of] at h
  by_cases hp : is_type .BooleanType (type_of P gt sub (.Param y (erase U) :: ctx) p) = true
  · exact hp
  · simp only [hp] at h
    cases h

/-- The body of a guard and its refinement have types where the guard has one, which is of the type
of the body. -/
theorem type_of_guardWrap_inv {P : Program} {gt : List Inst} {sub ctx : List Param} {ps qs xs : List Id}
    {ts : List Ty} {y y0 : Id} {b p : Expr} {T : Ty}
    (hps : ps.length = qs.length) (hxs : xs.length = qs.length) (hk : qs.map (ctx_type ctx) = ts.map some)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (h : type_of P gt sub ctx (guardWrap ps qs xs y y0 b p) = some T) :
    ∃ U, type_of P gt sub (varsCtx ps.reverse ts.reverse ctx) b = some U ∧
      is_type .BooleanType (type_of P gt sub
        (.Param y (erase U) :: varsCtx xs.reverse ts.reverse (.Param y0 U :: ctx)) p) = true ∧
      T = erase (erase U) := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have hkr : qs.reverse.map (ctx_type ctx) = ts.reverse.map some := by
    rw [List.map_reverse, hk, List.map_reverse]
  have hk0 : ∀ U, qs.reverse.map (ctx_type (.Param y0 U :: ctx)) = ts.reverse.map some := fun U => by
    rw [← hkr]
    exact List.map_congr_left fun z hz => ctx_type_cons_ne fun e => hy0 (e ▸ List.mem_reverse.1 hz)
  have h0 := h
  rw [guardWrap, type_of, type_of_letVars (by simp [hps]) hkr
    (fun x hx hm => hpq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm))] at h
  cases hb : type_of (.Program fs cs ss is eqs ft) gt sub (varsCtx ps.reverse ts.reverse ctx) b with
  | none => rw [hb] at h; cases h
  | some U =>
    rw [hb] at h
    simp only at h
    rw [type_of_letVars (by simp [hxs]) (hk0 U)
      (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm))] at h
    have hp := type_of_guardBody_inv (U := U) (by
      rw [ctx_type_varsCtx_not (fun h => hy0x (List.mem_reverse.1 h))]; simp [ctx_type]) h
    refine ⟨U, rfl, hp, ?_⟩
    rw [type_of_guardWrap hps hxs hk hpq hxq hy0 hy0x hb hp] at h0
    cases h0; rfl

/-- **The closure of a body that checks another refinement of its result type checks** where the closure
that checks the first one does, and the other one is a predicate on the result and the parameters `xs`,
with instances that the program accepts. -/
theorem value_checks_guardSwap {O : Oracle} (hO : O.SoundRest) {P : Program} {g g0 : List Inst}
    {L : List LambdaEntry} {ts : List Ty} {U : Ty} {cps : List Param} {ps qs xs : List Id} {y y0 : Id}
    {b p1 p : Expr}
    (hc : value_checks O P g L (.FunctionType ts U)
      (.ClosureV cps (guardWrap ps qs xs y y0 b p1) (.Env [] [])) = true)
    (hg : instances_ok P g g = true) (hf : FunsOk P g) (hg0 : instances_ok P g0 g0 = true)
    (hqs : param_ids cps = qs) (hq : qs.Nodup) (hpl : ps.length = qs.length) (hxl : xs.length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hp : is_type .BooleanType (type_of P g0 [] (.Param y (erase U) ::
      zip_params xs (erase_all (subst_types [] (param_types cps)))) p) = true)
    (hfv : ∀ z, occurs_free z p = true → z = y ∨ z ∈ xs)
    (hpb : pure_expr (program_sorts P) b = true) (hpp : pure_expr (program_sorts P) p = true)
    (hd : ∀ t ∈ param_types cps, declared_type (program_sorts P) t = true) :
    value_checks O P (g ++ g0) L (.FunctionType ts U)
      (.ClosureV cps (guardWrap ps qs xs y y0 b p) (.Env [] [])) = true := by
  obtain ⟨hts0, hty⟩ := vc_closure_typed hc
  have A1 : InstAgree (instL g) (instL (g ++ g0)) := by rw [instL_append]; exact instAgree_append _ _
  have A2 : InstAgree (instL g0) (instL (g ++ g0)) := instAgree_shadow hg hg0 hf
  have hl : qs.length = (erase_all (subst_types [] (param_types cps))).length := by
    rw [← hqs, length_param_ids_types, gw_erase_all_map, List.length_map, Inox.QEquiv.subst_types_length]
  rw [hqs] at hty
  generalize hpts : erase_all (subst_types [] (param_types cps)) = pts at hl hty hts0 hp
  have hpe : erase_all pts = pts := by rw [← hpts, erase_all_erase_all]
  have hk := ctx_types_zip hq hl
  obtain ⟨U0, hb, -, hU⟩ := type_of_guardWrap_inv hpl hxl hk hpq hxq hy0 hy0x (gw_is_type_some hty)
  have hb' := type_of_mono A1 hb
  have hpr : is_type .BooleanType (type_of P (g ++ g0) []
      (.Param y (erase U0) :: varsCtx xs.reverse pts.reverse (.Param y0 U0 :: zip_params qs pts)) p) = true := by
    rw [varsCtx_reverse (hxl.trans hl), hpe, ← erase_erase U0, ← hU]
    cases ht : type_of P g0 [] (.Param y (erase U) :: zip_params xs pts) p with
    | none => rw [ht] at hp; cases hp
    | some T =>
      rw [ht] at hp
      rw [type_of_mono A2 (Eq.trans (Inox.QEquiv.type_of_ctx_congr (P := P) (gt := g0) hO [] p _ _
        fun x hx => ?_) ht)]
      · exact hp
      · by_cases e : x = y
        · simp [ctx_type, e]
        · rw [ctx_type_cons_ne e, ctx_type_cons_ne e, gw_ctx_type_append]
          obtain ⟨t, ht'⟩ := gw_ctx_type_zip_mem ((hfv x hx).resolve_left e) (hxl.trans hl)
          rw [ht']; rfl
  have hgw := type_of_guardWrap hpl hxl hk hpq hxq hy0 hy0x hb' hpr
  rw [← hU] at hgw
  rw [value_checks]
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨tdec ?_, .inl ⟨⟨⟨?_, reads_declared_of hd⟩, rfl⟩, tdec ⟨[], ?_⟩⟩⟩
  · show erase_all (subst_types [] _) = _
    rw [hpts]; exact hts0
  · rw [pure_guardWrap, hpb, hpp]; rfl
  · show (ctx_bound [] [] && ctx_covers [] [] _ && declared_params _ [] && captured_typed O P (g ++ g0) L [] [] [] &&
      is_type (erase U) (type_of P (g ++ g0) [] (append_params (zip_params (param_ids cps)
        (erase_all (subst_types [] (param_types cps)))) []) _)) = true
    rw [hpts, append_params_eq, List.append_nil, hqs, hgw]
    simp [ctx_bound, ctx_covers, declared_params, captured_typed, is_type]

/-- **A guarded body with another guard has the type of the guarded body**, where the other guard is a
predicate on the result and the variables `xs`, which type checks under instances that agree with those of
the body. -/
theorem type_of_guardSwap {P : Program} {gt gt2 : List Inst} {qs ps xs : List Id} {ts : List Ty}
    {y y0 : Id} {b p p' : Expr} {T : Ty} (hA : InstAgree (instL gt2) (instL gt))
    (h : type_of P gt [] (zip_params qs ts) (guardWrap ps qs xs y y0 b p) = some T)
    (hq : qs.Nodup) (hl : qs.length = ts.length) (hpl : ps.length = qs.length) (hxl : xs.length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs)
    (hfv : ∀ z, occurs_free z p' = true → z = y ∨ z ∈ xs)
    (hp : ∀ c, (∀ x, occurs_free x p' = true →
      ctx_type c x = ctx_type (.Param y (erase T) :: zip_params xs (erase_all ts)) x) →
      type_of P gt2 [] c p' = some .BooleanType) :
    type_of P gt [] (zip_params qs ts) (guardWrap ps qs xs y y0 b p') = some T := by
  have hk := ctx_types_zip hq hl
  obtain ⟨U, hb, -, hU⟩ := type_of_guardWrap_inv hpl hxl hk hpq hxq hy0 hy0x h
  subst hU
  have hp' := type_of_mono hA (hp (.Param y (erase U) :: varsCtx xs.reverse ts.reverse (.Param y0 U :: zip_params qs ts))
    fun x hx => by
      by_cases e : x = y
      · subst e; simp [ctx_type, erase_erase]
      · rw [ctx_type_cons_ne e, ctx_type_cons_ne e, varsCtx_reverse (hxl.trans hl), gw_ctx_type_append]
        obtain ⟨t, ht⟩ := gw_ctx_type_zip_mem (ts := erase_all ts) ((hfv x hx).resolve_left e)
          (by rw [gw_erase_all_map, List.length_map]; exact hxl.trans hl)
        rw [ht]; rfl)
  exact type_of_guardWrap hpl hxl hk hpq hxq hy0 hy0x hb (by rw [hp']; simp [is_type])

end Inox.Joined