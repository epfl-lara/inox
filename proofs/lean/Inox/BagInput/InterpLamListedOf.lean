/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.CheckVars
public import Inox.EncNoTP
public import Inox.BagInput.TypesNoTP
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
# The encoded lambdas of the interpretations that aren't pure

For an interpretation of the input whose body isn't pure, that the input looks up for a function of the coverage, the
encoded lambda at the instances `interpInsts` is the interpretation of the encoded input: the oracle that lists the
interpretations of the encoded input that aren't pure lists it, it is closed, it mentions no type parameters where
the body mentions none, in a closed input whose interpretations mention none (the encoder annotates with the types
that typings give, `nt_encLamBody`, which mention none there, `type_of_noTP_ty`), and its body has the encoding of
the type of the body (`interpLamListed_of`). This is what the encoding of the closures of these lambdas asks of the
encoded side.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

theorem lamBodyCtx_zip {qs : List Id} {ts : List Ty} (hl : qs.length = ts.length) (he : erase_all ts = ts) :
    lamBodyCtx [] (zip_params qs ts) [] = zip_params qs ts := by
  obtain ⟨h1, h2⟩ := param_types_zip hl
  simp only [lamBodyCtx, entryCtxS, h1, h2, erase_substs_nil, he]
  simp only [subst_params, param_ids, erase_all, zip_params]
  exact QEquiv.append_params_nil' _

/-- The encoding of a body of `qskel` that isn't pure isn't pure: it is a quantifier or a connective of
propositions, which the encoder keeps. -/
theorem enc_nonPure_qskel {N : Bags.Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub ctx : List Param}
    {ss ss' : List ADTSort} {e : Expr} (h : qskel ss e = true) (hp : pure_expr ss e = false) :
    pure_expr ss' (enc N K P gt sub ctx e) = false := by
  rcases qskel_cases h with hp' | ⟨ps, b, rfl, -, -⟩ | ⟨es, hes, -⟩ | ⟨a, b, hab, -, -⟩ | ⟨a, rfl, -⟩ |
      ⟨a, b, c, rfl, -, -, -⟩
  · rw [hp'] at hp; cases hp
  · simp [enc, pure_expr]
  · rcases hes with rfl | rfl <;> simp [enc, pure_expr]
  · rcases hab with rfl | rfl <;> simp [enc, pure_expr]
  · simp [enc, pure_expr]
  · simp [enc, pure_expr]

theorem encLamBody_nonPure_qskel {N : Bags.Names} {K : EncCfg} {P : Program} {gt : List Inst}
    {sub ctx : List Param} {ss ss' : List ADTSort} {e : Expr} (h : qskel ss e = true) (hp : pure_expr ss e = false) :
    pure_expr ss' (encLamBody N K P gt sub ctx e) = false := by
  rcases encLamBody_cases (N := N) (K := K) (P := P) (gt := gt) (sub := sub) ctx e with e' | ⟨t, d, -, -, -, e'⟩ |
    ⟨us, d, ht, -, -, e'⟩ <;> rw [e']
  · exact enc_nonPure_qskel h hp
  · simp [pure_expr, pure_exprs, enc_nonPure_qskel (ss' := ss') (N := N) (K := K) (P := P) (gt := gt) (sub := sub)
      (ctx := ctx) h hp]
  · exfalso
    rcases qskel_cases h with hp' | ⟨ps, b, rfl, -, -⟩ | ⟨es, hes, -⟩ | ⟨a, b, hab, -, -⟩ | ⟨a, rfl, -⟩ |
        ⟨a, b, c, rfl, -, -, -⟩
    · rw [hp'] at hp; cases hp
    all_goals first
      | (rcases hes with rfl | rfl <;> exact absurd (propForm_of_typed ht (by simp)) (by simp [Inox.FMono.propForm]))
      | (rcases hab with rfl | rfl <;> exact absurd (propForm_of_typed ht (by simp)) (by simp [Inox.FMono.propForm]))
      | exact absurd (propForm_of_typed ht (by simp)) (by simp [Inox.FMono.propForm])

variable {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The interpretations of the input mention no type parameters: neither their type arguments, nor the
types of their parameters, nor that of their result. -/
def InterpsGround (R : InputRead) : Prop :=
  ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ R.interps →
    noTPs us = true ∧ noTPs pts = true ∧ noTP r = true

theorem noTP_of_erase {t : Ty} (h : noTP (erase t) = true) : noTP t = true :=
  noTP_of_sty t fun x => by
    rw [← TypeOfSubst.sty_erase (sI x) t, ← TypeOfSubst.sty_erase (sB x) t, TypeOfSubst.sty_noTP h,
      TypeOfSubst.sty_noTP h]

theorem noTPs_mem_of_erase : ∀ {ts : List Ty}, noTPs (erase_all ts) = true → ∀ t ∈ ts, noTP t = true
  | [], _, _, h => by simp at h
  | t :: ts, h, t', h' => by
    simp only [erase_all, noTPs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 h' with rfl | h'
    · exact noTP_of_erase h.1
    · exact noTPs_mem_of_erase h.2 t' h'

/-- A table of instances that type check in the input, whose interpretations mention no type parameters,
has instances of uninterpreted functions that mention none. -/
theorem groundI_of {R : InputRead} (hIG : InterpsGround R) {gt l : List Inst}
    (h : instances_ok R.program gt l = true) : GroundI l := by
  intro f us ts u hm
  obtain ⟨g, us', ps, pts, r, body, hl, hts, hu⟩ := TypeOfSubst.interpOk_of h f us ts u hm
  obtain ⟨hmi, ps', pts', r', b', he⟩ := Inox.Joined.lookup_interpretation_mem hl
  simp only [Interpretation.Interpretation.injEq] at he
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2, h3⟩ := hIG _ _ _ _ _ _ hmi
  refine ⟨noTPs_mem_of_erase h1, noTPs_mem_of_erase (hts ▸ noTPs_erase_all _ h2), noTP_of_erase (hu ▸ noTP_erase _ h3)⟩

/-- **The encoded lambda of an interpretation of the input whose body isn't pure**, that the input looks up for a
function of the coverage, at the instances `interpInsts`: the oracle that lists the interpretations of the encoded
input that aren't pure lists it, it is closed, it has no type parameters where the body has none (`hbT`), in a closed
input (`hcl`) whose interpretations mention none (`InterpsGround`), and its body has the encoding of the type of the
body of the input. -/
theorem interpLamListed_at {O : Oracle} (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hid : InterpsDeclared R0) (hW0 : InterpsWf R0.program)
    (hQS : InterpsQSkel R0) (hit : InputRead.InterpsTyped O R0)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    (Ls : List LambdaEntry)
    {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hp : pure_expr R0.sorts b = false)
    (hl : lookup_interpretation R0.interps f [] = .Ok (.Interpretation f us qs pts r b))
    {T : Ty} (hT : unintTyOf R0 f = some T) (hu : ∃ e ∈ C.sig.unint, e.1 = f)
    (hcl : TypeOfSubst.closedCheck R0.program = true) (hIG : InterpsGround R0) (hbT : noTPE b = true) :
    instances_ok R0.program (interpInsts C R0 T qs b) (interpInsts C R0 T qs b) = true ∧
      (∃ U, type_of R0.program (interpInsts C R0 T qs b) [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b = some U) ∧
      mem_lambda (encParams C.names (zip_params qs (erase_all pts)))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b) []
        (Ls ++ nonPureEntries Re.program) = true ∧
      (∀ x, occurs_free x (.Lambda (encParams C.names (zip_params qs (erase_all pts)))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b)) = false) ∧
      entryClosed (encParams C.names (zip_params qs (erase_all pts)))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b) [] = true ∧
      ∀ U, type_of R0.program (interpInsts C R0 T qs b) [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b = some U →
        ∃ ge, instances_ok Re.program ge ge = true ∧
          type_of Re.program ge [] (lamBodyCtx [] (encParams C.names (zip_params qs (erase_all pts))) [])
            (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b) =
            some (encTy C.names U) := by
  obtain ⟨⟨f', is, ks, k0⟩, hue, rfl⟩ := hu
  have hF := progFit_of hb hpf hef
  obtain ⟨hmi, _, _, _, _, hie⟩ := lookup_interpretation_mem hl
  simp only [Interpretation.Interpretation.injEq] at hie
  obtain ⟨-, rfl, -⟩ := hie
  -- the lengths and types of the parameters
  obtain ⟨hA, hd, -⟩ := unintDeclCheckP_spec h (unintTyOf_mem hT)
  rw [arrow_erase hA] at hd
  have hds : declared_types R0.sorts (erase_all (paramTysOf T)) = true := by
    simp only [declared_type, Bool.and_eq_true] at hd; exact hd.1
  have hpts := interp_pts_of hid hud hT hmi
  have ht := hit.2.2 _ [] _ (unintTyOf_mem hT) [] qs _ _ b hmi rfl
  simp only [List.zip_nil_right, Inox.Joined.tyAt_nil] at ht
  have hc := admissible_of_admitted ht.1.1
  rw [interpClosure_arrow hA] at hc
  obtain ⟨-, -, hq, -⟩ := QEquiv.closed_typed (P := R0.program) hO.toSoundRest (arrow_erase hA) hc
  have hlen : qs.length = (erase_all (paramTysOf T)).length := by
    have := congrArg List.length hq
    simpa [length_erase_all, length_param_types_interpParams] using this
  have hNP' : noTPs (erase_all (paramTysOf T)) = true := hpts ▸ noTPs_erase_all pts (hIG _ _ _ _ _ _ hmi).2.1
  rw [hpts]
  have hbc : lamBodyCtx [] (zip_params qs (erase_all (paramTysOf T))) [] = zip_params qs (erase_all (paramTysOf T)) :=
    lamBodyCtx_zip hlen (erase_all_erase_all _)
  rw [hbc]
  -- the instances
  obtain ⟨ps', pts', r', b', gt, hl', -, hEn⟩ := hE _ is ks k0 hue _ hT
  rw [hl] at hl'
  simp only [Result.Ok.injEq, Interpretation.Interpretation.injEq] at hl'
  obtain ⟨-, -, rfl, -, -, rfl⟩ := hl'
  have hEn' := interpInsts_spec hEn
  obtain ⟨hgt, -, hty, hgf, -⟩ := hEn'
  simp only [interpCtx] at hty
  refine ⟨hgt, ⟨_, hty⟩, ?_, ?_, ?_, ?_⟩
  · -- the oracle lists it
    have := mem_nonPureEntries_of hi hGP Ls hl hT ⟨_, hue, rfl⟩ hp (encLamBody_nonPure_qskel (hQS.qskel hmi) hp)
    rwa [erase_all_enc, erase_all_erase_all, ← encParams_zip] at this
  · -- it is closed
    have hc0 := hW0.closed _ _ _ _ _ _ hmi hp
    have := closed_encLamBody (N := C.names) (K := K_of C) (P := R0.program) (gt := interpInsts C R0 T qs b)
      (ctx := zip_params qs (erase_all (paramTysOf T))) (fun x t => fv_erase x t) (ts := pts) (ts' := pts)
      rfl hc0
    rw [ctxVars_nil_iff] at this
    rw [hpts, erase_all_enc, erase_all_erase_all] at this
    rw [encParams_zip]
    exact this
  · -- no type parameters
    simp only [entryClosed, noTPPs, Bool.and_true, Bool.and_eq_true]
    refine ⟨noTPPs_encParams _ _ (noTPPs_zip _ hNP'), ?_⟩
    have hbT' : anyE isAsmE tq b = false := by simpa [noTPE] using hbT
    have := nt_encLamBody (N := C.names) (K := K_of C) (P := R0.program) (gt := interpInsts C R0 T qs b) (sub := [])
      (fun t ht => by show noTP (erase t) = true; exact noTP_erase _ ht)
      (fun ctx e U hc he hU => type_of_noTP_ty [] (TypeOfSubst.sigOk_of hgt) (TypeOfSubst.arity_of_ok hgt) hcl
        (TypeOfSubst.interpOk_of hgt) (groundI_of hIG hgt) hc he hU)
      (noTPPs_zip qs hNP') hbT'
    simpa [noTPE] using this
  · -- the typing
    intro U hU
    rw [hty] at hU
    cases hU
    have hpe : TysDecl (program_sorts Re.program) (enc C.names (K_of C) R0.program (interpInsts C R0 T qs b) []
        (zip_params qs (erase_all (paramTysOf T))) b) :=
      (tysDecl_enc_qskel (sub := []) hF.declEnc (fun t ht => declared_erase _ _ ht)
        (fun x u h => by simp [ctx_type] at h)
        (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc)
          (instances_declared_gen hUD (declCheck_funs hdc) hgt)
          (fun x u h => by simp [ctx_type] at h) hc he hT) _).1 _ (Nat.lt_succ_self _) _
        (ctxDeclared_zip hds) (hQS.qskel hmi)
    obtain ⟨gb, hokb, -, htb, hdb, -⟩ := enc_typed_insts hF hIF hgt hty hgf hpe
    refine ⟨gb, hokb, ?_⟩
    rw [encParams_zip, lamBodyCtx_zip (by rw [encTys_length]; exact hlen)
      (by rw [erase_all_enc, erase_all_erase_all])]
    rw [← encParams_zip]
    exact encLamBody_typed hdb hty (erase_erase _) htb

/-- `interpLamListed_at` with some instances. -/
theorem interpLamListed_of {O : Oracle} (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hid : InterpsDeclared R0) (hW0 : InterpsWf R0.program)
    (hQS : InterpsQSkel R0) (hit : InputRead.InterpsTyped O R0)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    (Ls : List LambdaEntry)
    {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hp : pure_expr R0.sorts b = false)
    (hl : lookup_interpretation R0.interps f [] = .Ok (.Interpretation f us qs pts r b))
    (hT : ∃ T, unintTyOf R0 f = some T) (hu : ∃ e ∈ C.sig.unint, e.1 = f)
    (hcl : TypeOfSubst.closedCheck R0.program = true) (hIG : InterpsGround R0) (hbT : noTPE b = true) :
    ∃ gi, instances_ok R0.program gi gi = true ∧
      (∃ U, type_of R0.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b = some U) ∧
      mem_lambda (encParams C.names (zip_params qs (erase_all pts)))
        (encLamBody C.names (K_of C) R0.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b) []
        (Ls ++ nonPureEntries Re.program) = true ∧
      (∀ x, occurs_free x (.Lambda (encParams C.names (zip_params qs (erase_all pts)))
        (encLamBody C.names (K_of C) R0.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b)) = false) ∧
      entryClosed (encParams C.names (zip_params qs (erase_all pts)))
        (encLamBody C.names (K_of C) R0.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b) [] = true ∧
      ∀ U, type_of R0.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b = some U →
        ∃ ge, instances_ok Re.program ge ge = true ∧
          type_of Re.program ge [] (lamBodyCtx [] (encParams C.names (zip_params qs (erase_all pts))) [])
            (encLamBody C.names (K_of C) R0.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b) =
            some (encTy C.names U) := by
  obtain ⟨T, hT⟩ := hT
  exact ⟨_, interpLamListed_at hO hi hb hpf hef hdc hUD hE h hud hIF hid hW0 hQS hit hGP Ls hp hl hT hu hcl hIG hbT⟩

end Inox.BagInput
