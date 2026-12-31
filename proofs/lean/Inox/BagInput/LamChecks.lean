/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.AdmHooksOf
public import Inox.BagInput.ClosureHook
public import Inox.Joined.FreeVars
public import Inox.LamCheck
public import Inox.BagInput.LamEncOf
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
# The encoded closures of the lambdas of the input pass value checks

The closures of the lambda entries of the input encode to closures of the entries of the encoded
program, which `value_checks` accepts by the rule of entries: in the context of their entry, at the
encoded type bindings. What that rule asks of the body is its type, which nothing about the encoder
gives for a body from a certificate, so a check gives it: `lamTypedCheck` types each encoded body of
a certificate of the lambdas (`LamCert`) in the encoded program, under instances `Ge`, at the
encoding of the type of the body of the entry in the input, under instances `Gi`, and asks that the
encoded parameters be the encodings of the parameters. It is computable.

`lamsCheckT_sound` gives `LamEnc` with `QLt`, the facts of `QLe` and these, and `qLt_qLD` gives
`QLD` from `QLt`, for closures whose contexts are of declared types, as `QLD` has them, so that
`LamEnc` with `QLD`, which `fnsForward_of` takes with `admHooks_of`, follows (`lamEnc_mono`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## Lemmas -/

theorem env_subst_encTBs {O : Oracle} (hO : O.Sound) (N : Bags.Names) :
    ∀ tys : List TypeBinding, env_subst O (encTBs N tys) = encParams N (env_subst O tys)
  | [] => rfl
  | .TypeBinding x t env :: rest => by
    simp only [encTBs, encTB, env_subst, encParams, resolve_enc hO, env_subst_encTBs hO N rest]

/-! ## The check -/

/-- The context of the body of a lambda `.Lambda ps b` of an entry with the context `ctx`, at the
substitution `sub`. -/
abbrev lamBodyCtx (sub ps ctx : List Param) : List Param :=
  append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps))))
    (entryCtxS sub ctx)

/-- Whether an optional type is the given type. -/
def optTyIs : Option Ty → Ty → Bool
  | some a, b => tyBeq a b
  | none, _ => false

theorem optTyIs_eq : ∀ {o : Option Ty} {t : Ty}, optTyIs o t = true → o = some t
  | some a, b, h => by simp only [optTyIs] at h; rw [tyBeq_eq a b h]
  | none, _, h => by simp [optTyIs] at h

/-- The encoded parameters of each entry of the certificate `C` are the encodings of the
parameters, and its encoded body has, in the encoded program `Pe` under the instances `Ge`, at the
encoded substitution and in the encoded context, the encoding of the type of the body of the entry
in the input `Pi` under the instances `Gi`. -/
def lamTypedCheck (N : Bags.Names) (Pi : Program) (Gi : List Inst) (Pe : Program) (Ge : List Inst)
    (C : List (LambdaEntry × LamCert)) : Bool :=
    C.all fun p => match p.1 with
      | .LambdaEntry ps b ctx =>
        BagInput.paramsEq p.2.ps' (encParams N ps) &&
          (Joined.fvE (.Lambda p.2.ps' p.2.body')).all (fun x => mem_id x (param_ids ctx)) &&
          match type_of Pi Gi p.2.sub (lamBodyCtx p.2.sub ps ctx) b with
          | some U => optTyIs (type_of Pe Ge (encParams N p.2.sub)
              (lamBodyCtx (encParams N p.2.sub) p.2.ps' (encParams N ctx)) p.2.body') (encTy N U)
          | none => false

/-- What `lamsCheck` and `lamTypedCheck` give of the encoded entry of a closure of an entry of the
input with the type bindings `tys`: those of `QLe`, the encoded parameters, the variables that the encoded lambda
reads among those of the entry, and the type of the encoded body, where the type bindings are declared. -/
def QLt (O : Oracle) (N : Bags.Names) (S : Sig) (Pi Pe : Program) (Le : List LambdaEntry) (ps : List Param) (b : Expr)
    (ctx : List Param) (tys : List TypeBinding) (ps' : List Param) (b' : Expr)
    (tys' : List TypeBinding) : Prop :=
  QLe N Le ps b ctx tys ps' b' tys' ∧ ps' = encParams N ps ∧
    (∀ x, occurs_free x (.Lambda ps' b') = true → x ∈ param_ids ctx) ∧
    (∀ gt0 U, declared_params (program_sorts Pi) (env_subst O tys) = true → instances_ok Pi gt0 gt0 = true →
      type_of Pi gt0 (env_subst O tys) (lamBodyCtx (env_subst O tys) ps ctx) b = some U →
      ∃ ge, instances_ok Pe ge ge = true ∧
        type_of Pe ge (env_subst O tys') (lamBodyCtx (env_subst O tys') ps' (encParams N ctx)) b' =
          some (encTy N U)) ∧
    ∀ gt0 U, instances_ok Pi gt0 gt0 = true →
      type_of Pi gt0 (env_subst O tys) (lamBodyCtx (env_subst O tys) ps ctx) b = some U →
      dropBodyOk N S U b' = true

/-- Whether the encoded bodies of the entries of a certificate call the function that drops keys where
the types of the closures of the entries are of `dropsAt`, at the types of the bodies of the entries
under the instances `Gi`. -/
def lamDropCheck (N : Bags.Names) (S : Sig) (Pi : Program) (Gi : List Inst) (C : List (LambdaEntry × LamCert)) :
    Bool :=
  C.all fun p => match p.1 with
    | .LambdaEntry ps b ctx => match type_of Pi Gi p.2.sub (lamBodyCtx p.2.sub ps ctx) b with
      | some U => dropBodyOk N S U p.2.body'
      | none => true

theorem lamEnc_mono {O : Oracle} {N : Bags.Names} {S : Sig} {T0 : Nat → Ty} {K : EncCfg} {P : Program}
    {gt : List Inst} {L : List LambdaEntry}
    {QL1 QL2 : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    {ps : List Param} {b : Expr} {tys : List TypeBinding}
    (hm : ∀ ctx ps' b' tys', mem_lambda ps b ctx L = true → QL1 ps b ctx tys ps' b' tys' →
      QL2 ps b ctx tys ps' b' tys')
    (h : LamEnc O N S T0 K P gt L QL1 ps b tys) : LamEnc O N S T0 K P gt L QL2 ps b tys := by
  intro ctx ts u hmem hd hpts hty
  obtain ⟨Te', cl, ub, Γ, ps', b', tys', he, hT, hA, hΓ, hq⟩ := h ctx ts u hmem hd hpts hty
  exact ⟨Te', cl, ub, Γ, ps', b', tys', he, hT, hA, hΓ, hm ctx ps' b' tys' hmem hq⟩

/-- `lamsCheck_sound` with `lamTypedCheck`: `LamEnc` with `QLt`. -/
theorem lamsCheckT_sound {O : Oracle} (hO : O.Sound) {N : Bags.Names} {S : CSig} {S0 : Sig}
    (hS : S.sig.Grows S0) {Te : Types} {T0 : Nat → Ty} (he : ∀ i, erase (T0 i) = T0 i)
    {g : List (Id × Kind) → Expr → Kind} {K : EncCfg} {P : Program} {gt : List Inst}
    {Le L : List LambdaEntry} {C : List (LambdaEntry × LamCert)} {Pe : Program} {Gi Ge : List Inst}
    (h : lamsCheck N S Te g K P gt Le C = true) (hGi : InstsHold P Gi) (hGe : InstsHold Pe Ge)
    (ht : lamTypedCheck N P Gi Pe Ge C = true) (hdc : lamDropCheck N S0 P Gi C = true)
    {ps : List Param} {b : Expr} {tys : List TypeBinding}
    (hTy : TysAt O N S0.quant (TeOf Te) T0 tys (encTBs N tys))
    (hin : ∀ ctx, mem_lambda ps b ctx L = true →
      ∃ c, (LambdaEntry.LambdaEntry ps b ctx, c) ∈ C ∧ c.sub = env_subst O tys) :
    LamEnc O N S0 T0 K P gt L (QLt O N S0 P Pe Le) ps b tys := by
  intro ctx ts u hm _ hpts hty
  obtain ⟨c, hcm, hcs⟩ := hin ctx hm
  simp only [lamTypedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  have htc := ht _ hcm
  obtain ⟨⟨hpe, hfv⟩, htc⟩ := htc
  have hps' := BagInput.paramsEq_eq hpe
  simp only [lamsCheck, List.all_eq_true] at h
  have hc := h _ hcm
  simp only at hc
  rw [entryCtx_eq, ← hcs] at hty
  rw [← hcs] at hpts
  simp only [lamCheck, hty, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨henc, hctx⟩, hcmp⟩, hle⟩ := hc
  have hk : Encoded.kindOf K (.FunctionType (erase_all (subst_types c.sub (param_types ps))) (erase u)) =
      Encoded.kindOf K (.FunctionType ts u) := by
    rw [hpts]; simp only [Encoded.kindOf, kindsOf_erase, kindOf_erase]
  rw [hk] at henc
  refine ⟨TeOf Te, c.cl, c.u, fun x => c.ctx.lookup x, c.ps', c.body', encTBs N tys,
    (encodesCheck_sound henc).grow hS, hTy, lamArgs_of hO hS he hTy hpts hcmp, fun x kx hx _ => ?_, ⟨⟨rfl, hle⟩, hps',
      fun x hx => Inox.Canon.mem_id_iff.1 (hfv x (Joined.fvE_sound _ hx)), ?_, ?_⟩⟩
  · have hm' := List.all_eq_true.1 hctx _ (lookup_mem_of_eq hx)
    rw [entryCtx_eq, ← hcs]
    split at hm'
    · rename_i t ht; exact ⟨t, ht, kindEq_eq hm'⟩
    · cases hm'
  · intro gt0 U _ hok0 hU
    rw [← hcs] at hU
    split at htc
    · rename_i Uc hUc
      have e := type_of_unique (.of_ok hok0) hGi hU hUc
      subst e
      obtain ⟨ge, hge, hA⟩ := hGe
      refine ⟨ge, hge, type_of_mono hA ?_⟩
      rw [env_subst_encTBs hO, ← hcs]
      exact optTyIs_eq htc
    · cases htc
  · intro gt0 U hok0 hU
    rw [← hcs] at hU
    have hd := List.all_eq_true.1 hdc _ hcm
    simp only at hd
    split at htc
    · rename_i Uc hUc
      rw [hUc] at hd
      have e := type_of_unique (.of_ok hok0) hGi hU hUc
      subst e
      exact hd
    · cases htc

/-- The variable of a parameter of a list is among its identifiers. -/
theorem mem_param_ids_of : ∀ {ctx : List Param} {x : Id} {T : Ty}, Param.Param x T ∈ ctx → x ∈ param_ids ctx
  | [], _, _, h => by cases h
  | .Param y U :: r, x, T, h => by
    simp only [param_ids, List.mem_cons]
    rcases List.mem_cons.1 h with e | h
    · cases e; exact .inl rfl
    · exact .inr (mem_param_ids_of h)

/-- The types of an entry's context are as many as its variables. -/
theorem entryTys_length (s : List Param) : ∀ ctx : List Param,
    (param_ids ctx).length = (erase_all (subst_params s ctx)).length
  | [] => rfl
  | .Param _ _ :: ctx => by simp [param_ids, subst_params, entryTys_length s ctx]

/-! ## The encoded closures check -/

section
variable {O : Oracle} {N : Bags.Names} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
  {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
  {eqv2 : FunctionEquality} {ft2 : FunctionTypes}

/-- `QLt` gives `QLD`: the encoded closure checks by the rule of entries,
where the encoded lambdas `Le` are those that `value_checks` reads. -/
theorem qLt_qLD (hO : O.Sound)
    (hDe : ∀ t, declared_type ss t = true → declared_type ss' (encTy N t) = true) {Le : List LambdaEntry}
    {ps : List Param} {b : Expr} {ctx : List Param} {tys : List TypeBinding} {ps' : List Param}
    {b' : Expr} {tys' : List TypeBinding}
    {S : Sig} (h : QLt O N S (.Program fs cs ss is' eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) Le ps b ctx tys ps' b' tys') :
    QLD O (.Program fs cs ss is' eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) Le ss N ps b ctx tys ps' b' tys' := by
  obtain ⟨⟨rfl, hmem⟩, rfl, hfv, htyp, -⟩ := h
  intro ts u vars vars' hpts ⟨gt0, hok0, hty0⟩ hcb hLd hds hQv hd
  obtain ⟨ge, hge, htb⟩ := htyp gt0 (erase u) hds hok0 hty0
  -- the captured values
  obtain ⟨gc, hokc, hfoc, hallc⟩ := combine_gen (P := .Program fs' cs' ss' is2 eqv2 ft2)
    (fun x g => ∀ v t, lookup_var vars x = .Ok v → ctx_type (entryCtx O tys ctx) x = some t →
      ∃ v', lookup_var vars' x = .Ok v' ∧
        value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g Le (encTy N (erase t)) v' = true)
    (fun x g g' hA h v t h2 h3 => by
      obtain ⟨v', hv', hc'⟩ := h v t h2 h3
      exact ⟨v', hv', value_checks_mono hA _ _ (Nat.lt_succ_self _) _ hc'⟩)
    (param_ids ctx) (fun x _ => by
      by_cases hx : ∃ v t, lookup_var vars x = .Ok v ∧ ctx_type (entryCtx O tys ctx) x = some t
      · obtain ⟨v, t, h2, h3⟩ := hx
        obtain ⟨v', hv', hq⟩ := hQv x v t h2 h3
        obtain ⟨T, hT, rfl⟩ := ctx_type_entry _ h3
        obtain ⟨g, hok, hfo, hcg⟩ := hq (by
          rw [erase_erase, erase_erase]
          exact declared_erase _ _ (declared_subst (fun y w hy => ctxDeclared_params hds y w hy) _
            (declared_mem hLd hT)))
        refine ⟨g, hok, hfo, fun v1 t1 h2' h3' => ?_⟩
        rw [h2] at h2'; cases h2'
        rw [h3] at h3'; cases h3'
        exact ⟨v', hv', by simpa only [erase_erase] using hcg⟩
      · exact ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h,
          fun v t h2 h3 => absurd ⟨v, t, h2, h3⟩ hx⟩)
  refine ⟨ge ++ gc, instances_ok_append hge hokc (funsOk_of_ok hge),
    funsOk_append (funsOk_of_ok hge) hfoc, ?_⟩
  have hA1 : InstAgree (instL ge) (instL (ge ++ gc)) := by rw [instL_append]; exact instAgree_append _ _
  have hA2 := instAgree_shadow hge hokc (funsOk_of_ok hge)
  have hsub := env_subst_encTBs hO N tys
  -- the types of the parameters
  have hp : erase_all (subst_types (env_subst O (encTBs N tys)) (param_types (encParams N ps))) =
      encTys N (erase_all ts) := by
    rw [hsub, param_types_encParams, eraseAll_subst_enc, hpts]
  -- the context of the entry, encoded
  have hctx : entryCtxS (env_subst O (encTBs N tys)) (encParams N ctx) =
      encParams N (entryCtx O tys ctx) := by
    rw [hsub, entryCtx_eq]
    simp only [entryCtxS, param_ids_encParams, subst_encParams, erase_all_enc, encParams_zip]
  simp only [erase, encTy]
  rw [value_checks]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by rw [hp, erase_all_enc, erase_all_erase_all], .inr ⟨encParams N ctx, ?_⟩⟩
  refine ⟨⟨⟨⟨hmem, encParams_decl hDe _ hLd⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- the type bindings are declared
    rw [hsub]; exact encParams_decl hDe _ hds
  · -- the captured variables are bound
    show ctx_bound (entryCtxS (env_subst O (encTBs N tys)) (encParams N ctx)) vars' = true
    rw [hctx]
    refine ctx_bound_of fun x t' hm => ?_
    obtain ⟨t, ht⟩ := mem_encParams hm
    obtain ⟨t1, ht1⟩ := Encoded.ctx_type_of_mem ht
    obtain ⟨v, hv⟩ := lookup_of_ctx_bound hcb ht1
    obtain ⟨v', hv', -⟩ := hQv x v t1 hv ht1
    exact ⟨v', hv'⟩
  · -- the variables that the encoded lambda reads have types
    refine Encoded.ctx_covers_of fun x v' _ hf => ?_
    exact ctx_type_zip_some (tys := erase_all (subst_params (env_subst O (encTBs N tys)) (encParams N ctx)))
      (entryTys_length _ _) (by rw [param_ids_encParams]; exact hfv x hf)
  · -- the captured values check
    show captured_typed O _ _ Le (entryCtxS (env_subst O (encTBs N tys)) (encParams N ctx)) [] vars' = true
    rw [hctx]
    refine Encoded.captured_typed_of fun x v' t' _ hl' ht' => ?_
    rw [ctx_type_encParams] at ht'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ht'
    obtain ⟨v, hv⟩ := lookup_of_ctx_bound hcb ht
    obtain ⟨w, hw, hcw⟩ := hallc x (by
      obtain ⟨T, hT, -⟩ := ctx_type_entry _ ht
      exact mem_param_ids_of hT) v t hv ht
    rw [hl'] at hw; cases hw
    rw [erase_enc]
    exact value_checks_mono hA2 _ _ (Nat.lt_succ_self _) _ hcw
  · -- the body
    simp only [is_type, erase_encTy_erase]
    have := type_of_mono hA1 htb
    simp only [lamBodyCtx] at this
    rw [this, erase_enc, erase_erase]
    simp

/-- `QLt` gives `QLS`: where the closure is of a type of `dropsAt`, the encoded body calls the function
that drops keys. -/
theorem qLt_qLS {S : Sig} {Pi Pe : Program} {Le : List LambdaEntry} {ps : List Param} {b : Expr}
    {ctx : List Param} {tys : List TypeBinding} {ps' : List Param} {b' : Expr} {tys' : List TypeBinding}
    (h : QLt O N S Pi Pe Le ps b ctx tys ps' b' tys') : QLS O Pi N S ps b ctx tys ps' b' tys' :=
  fun gt0 _ U hok0 hU hd => dropBodyOk_sound (h.2.2.2.2 gt0 U hok0 hU) hd

end

/-! ## For a coverage -/

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- `lamEnc_of` with `lamTypedCheck`: the closures of the lambdas `Ls` of the input whose type
bindings make an instantiation that the certificate lists, have the encodings that `LamEnc` asks with `QLD`, which `admHooks_of` takes. -/
theorem lamEncD_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hcl : elemsClosedCheck C = true)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    {g : List (Id × Kind) → Expr → Kind} {gt : List Inst}
    {Le Ls : List LambdaEntry} {Cc : List (LambdaEntry × LamCert)} {Gi Ge : List Inst}
    (hlc : lamsCheck C.names C.sig C.elems g (K_of C) R0.program gt Le Cc = true)
    (hGi : InstsHold R0.program Gi) (hGe : InstsHold Re.program Ge)
    (hlt : lamTypedCheck C.names R0.program Gi Re.program Ge Cc = true)
    (hdc : lamDropCheck C.names C.sig.sig R0.program Gi Cc = true)
    {ps : List Param} {b : Expr} {tys : List TypeBinding} (hn : TysRel C.names tys (encTBs C.names tys))
    (hin : ∀ ctx, mem_lambda ps b ctx Ls = true →
      ∃ c, (LambdaEntry.LambdaEntry ps b ctx, c) ∈ Cc ∧ c.sub = env_subst O tys) :
    LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.program gt Ls
      (QLDS O R0.program Re.program Le R0.sorts C.names (sigOf C)) ps b tys := by
  have hF := progFit_of hb hpf hef
  have h0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hT : TysAt O C.names (sigOf C).quant (TeOf C.elems) (elemsAt C) tys (encTBs C.names tys) :=
    TysAt.of_nil hO h0 (fun i T hm => by
      have := List.all_eq_true.1 hcl _ hm
      simpa using this) hn
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  exact lamEnc_mono (fun ctx _ _ _ _ hq => ⟨qLt_qLD hO hF.declEnc hq, qLt_qLS hq⟩)
    (lamsCheckT_sound hO (L := Ls) (sigOf_grows hfa) (coverCheck_sigOf hO hTW hR hok h hi hc).2.erased hlc hGi hGe hlt
      hdc hT hin)

end

end Inox.BagInput
