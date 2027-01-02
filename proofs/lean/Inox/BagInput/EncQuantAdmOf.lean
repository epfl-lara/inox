/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.UnintInterps
public import Inox.Joined.InterpLams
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
# The encoded input admits the encodings of the interpretations that aren't pure

The encoding of an interpretation of the input whose body isn't pure, such as one with quantifiers, is the
interpretation of the encoded input (`allInterps`), whose body has no lambdas and type checks at the encoded type of
the result (`enc_typed_insts`, with declared type arguments by `tysDecl_enc_qskel`). Its closure, which captures
nothing, is then checked in the encoded program: by the case of `value_checks` for pure bodies where its body is
pure, and otherwise by the case for listed lambdas, where the oracle lists the interpretations of the encoded input
that aren't pure (`nonPureEntries`). So `EncClosureAdm` holds of it (`encClosureAdm_of`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

theorem interpParams_zip : ∀ {qs : List Id} {ts : List Ty}, qs.length = ts.length →
    interpParams qs ts = zip_params qs ts
  | [], _, _ => by simp [interpParams, zip_params]
  | _ :: _, [], h => by simp at h
  | x :: qs, t :: ts, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [interpParams, zip_params, interpParams_zip h]

theorem length_param_types_interpParams : ∀ (qs : List Id) (ts : List Ty),
    (param_types (interpParams qs ts)).length = qs.length
  | [], _ => by simp [interpParams, param_types]
  | _ :: qs, [] => by simp [interpParams, param_types, length_param_types_interpParams qs []]
  | _ :: qs, _ :: ts => by simp [interpParams, param_types, length_param_types_interpParams qs ts]

section Shapes
variable {O : Oracle} {N : Bags.Names}

/-- **An encoded closure without captured values, of a body that has the encoded type of the result in the
context of its parameters, is checked at the encoded type**, where its body is pure or the lambdas list it. -/
theorem closure_check_nil {P' : Program} {gt' : List Inst} {L' : List LambdaEntry}
    {ts : List Ty} {u : Ty} {ps : List Param} {b' : Expr}
    (hpts : erase_all (param_types ps) = erase_all ts)
    (hdp : declared_params (program_sorts P') (encParams N ps) = true)
    (hty : type_of P' gt' [] (zip_params (param_ids ps) (encTys N (erase_all (param_types ps)))) b' =
      some (encTy N (erase u)))
    (hL : pure_expr (program_sorts P') b' = false → mem_lambda (encParams N ps) b' [] L' = true) :
    value_checks O P' gt' L' (encTy N (erase (.FunctionType ts u)))
      (.ClosureV (encParams N ps) b' (.Env [] [])) = true := by
  have hty' : type_of P' gt' [] (append_params (zip_params (param_ids ps)
      (encTys N (erase_all (param_types ps)))) []) b' = some (encTy N (erase u)) := by
    rw [QEquiv.append_params_nil']; exact hty
  cases hp : pure_expr (program_sorts P') b'
  · have hp' : erase_all (subst_types [] (param_types (encParams N ps))) =
        encTys N (erase_all (param_types ps)) := by
      rw [erase_substs_nil, param_types_encParams, erase_all_enc]
    simp only [erase, encTy]
    rw [value_checks]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [env_subst, hp', param_ids_encParams]
    refine ⟨by rw [hpts, erase_all_enc, erase_all_erase_all], .inr ⟨[], ?_⟩⟩
    simp [hL hp, declared_params, ctx_bound, ctx_covers, captured_typed, zip_params, param_ids, subst_params,
      hty', is_type, erase_enc, erase_erase]
  · exact closure_check hpts hp (reads_declared_of_declared hdp) (by simp [ctx_bound]) (by simp [ctx_covers])
      (by simp [declared_params]) (by simp [captured_typed]) hty'

end Shapes

variable {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The oracle lists the encoded interpretation of a function of the coverage**, that the input looks up, whose
body isn't pure, where the encoded body isn't pure either. -/
theorem mem_nonPureEntries_of (hi : Re.interps = allInterps C R0 Re)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true) (Ls : List LambdaEntry)
    {f k : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {c : Expr} {T : Ty}
    (hl : lookup_interpretation R0.interps f [] = .Ok (.Interpretation k us qs pts r c))
    (hT : unintTyOf R0 f = some T) (hu : ∃ e ∈ C.sig.unint, e.1 = f) (hp : pure_expr R0.sorts c = false)
    (hpb : pure_expr (program_sorts Re.program) (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
      (zip_params qs (erase_all (paramTysOf T))) c) = false) :
    mem_lambda (zip_params qs (erase_all (encTys C.names (erase_all (paramTysOf T)))))
      (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
        (zip_params qs (erase_all (paramTysOf T))) c) [] (Ls ++ nonPureEntries Re.program) = true := by
  have hgc : guardCheck C R0 Re f = false := by
    cases hg : guardCheck C R0 Re f
    · rfl
    · have := hGP f hg
      simp only [inBody, hl, hp] at this
      cases this
  have hmi : Interpretation.Interpretation f [] qs (encTys C.names (erase_all (paramTysOf T)))
      (encTy C.names (erase (resTyOf T))) (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
        (zip_params qs (erase_all (paramTysOf T))) c) ∈ pIs Re.program := by
    change _ ∈ Re.interps
    rw [hi, allInterps, guardedInterps]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    obtain ⟨e, he, rfl⟩ := hu
    refine List.mem_filterMap.2 ⟨e, he, ?_⟩
    have hen : encInterp C R0 e.1 = some (.Interpretation e.1 [] qs (encTys C.names (erase_all (paramTysOf T)))
        (encTy C.names (erase (resTyOf T))) (encLamBody C.names (K_of C) R0.program
          (interpInsts C R0 T qs c) [] (zip_params qs (erase_all (paramTysOf T))) c)) := by
      simp only [encInterp, hl, hT]; rfl
    simp only [guardedInterp, hen, Option.map_some, Option.some.injEq, Interpretation.Interpretation.injEq,
      true_and]
    rcases guardedBody_cases C R0 Re e.1 qs (inBody R0 e.1) (encLamBody C.names (K_of C) R0.program
        (interpInsts C R0 T qs c) [] (zip_params qs (erase_all (paramTysOf T))) c) with e' | ⟨-, -, -, -, -, -, -, hc', -⟩
    · exact e'
    · rw [hgc] at hc'; cases hc'
  rw [mem_lambda_iff]
  refine List.mem_append_right _ (List.mem_map.2 ⟨([], zip_params qs (erase_all (encTys C.names
    (erase_all (paramTysOf T)))), encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
      (zip_params qs (erase_all (paramTysOf T))) c), List.mem_flatMap.2 ⟨_, hmi, ?_⟩, ?_⟩)
  · have hpb' : pure_expr (pSs Re.program) (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
        (zip_params qs (erase_all (paramTysOf T))) c) = false := hpb
    dsimp only; rw [hpb']; exact List.mem_singleton_self _
  · simp [lamEntry, lamFrees, freeCtx, eCtx]

/-- **The encoded input admits the encoding of an interpretation of the input whose body isn't pure**, at the type of
its function, where the oracle lists the interpretations of the encoded input that aren't pure. -/
theorem encClosureAdm_of (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0)
    (h : unintDeclCheckP C R0 = true) (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hQS : InterpsQSkel R0)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    (O : Oracle) (Ls : List LambdaEntry)
    {f k : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {c : Expr} {T : Ty}
    (hl : lookup_interpretation R0.interps f [] = .Ok (.Interpretation k us qs pts r c))
    (hT : unintTyOf R0 f = some T) (hu : ∃ e ∈ C.sig.unint, e.1 = f)
    (hq : erase_all (param_types (interpParams qs (erase_all (paramTysOf T)))) = erase_all (paramTysOf T))
    (hp : pure_expr R0.sorts c = false) (hEn : InterpEncodable C R0 T qs c (interpInsts C R0 T qs c)) :
    EncClosureAdm O C R0 Re (Ls ++ nonPureEntries Re.program) T qs c := by
  have hF := progFit_of hb hpf hef
  obtain ⟨hgt, -, hty, hgf, -⟩ := hEn
  simp only [interpCtx] at hty
  obtain ⟨hA, hd, -⟩ := unintDeclCheckP_spec h (unintTyOf_mem hT)
  rw [arrow_erase hA] at hd
  have hds : declared_types R0.sorts (erase_all (paramTysOf T)) = true := by
    simp only [declared_type, Bool.and_eq_true] at hd; exact hd.1
  have hgtd := instances_declared_gen hUD (declCheck_funs hdc) hgt
  have hm := (lookup_interpretation_mem hl).1
  have hlen : qs.length = (erase_all (paramTysOf T)).length := by
    have := congrArg List.length hq
    simpa [length_erase_all, length_param_types_interpParams] using this
  -- the encoding of the body type checks
  have hpe : TysDecl (program_sorts Re.program) (enc C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
      (zip_params qs (erase_all (paramTysOf T))) c) :=
    (tysDecl_enc_qskel (sub := []) hF.declEnc (fun t ht => declared_erase _ _ ht)
      (fun x u h => by simp [ctx_type] at h)
      (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
        (fun x u h => by simp [ctx_type] at h) hc he hT) _).1 _ (Nat.lt_succ_self _) _
      (ctxDeclared_zip hds) (hQS.qskel hm)
  obtain ⟨gb, hokb, hfob, htb, hdb, -⟩ := enc_typed_insts hF hIF hgt hty hgf hpe
  have htl := encLamBody_typed hdb hty (erase_erase _) htb
  -- its closure is checked
  have hps : encParams C.names (interpParams qs (erase_all (paramTysOf T))) =
      zip_params qs (erase_all (encTys C.names (erase_all (paramTysOf T)))) := by
    rw [encParams_interpParams, interpParams_zip (by rw [encTys_length]; exact hlen), erase_all_enc,
      erase_all_erase_all]
  have hck : value_checks O Re.program gb (Ls ++ nonPureEntries Re.program)
      (encTy C.names (erase (.FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T)))))
      (.ClosureV (encParams C.names (interpParams qs (erase_all (paramTysOf T))))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
          (zip_params qs (erase_all (paramTysOf T))) c) (.Env [] [])) = true := by
    refine closure_check_nil (hq.trans (erase_all_erase_all _).symm) ?_ ?_ fun hpb => ?_
    · rw [interpParams_zip hlen]
      exact encParams_decl hF.declEnc _ (declared_params_zip _ hds)
    · rw [param_ids_interpParams, hq, ← encParams_zip, erase_erase]
      exact htl
    · rw [hps]
      exact mem_nonPureEntries_of hi hGP Ls hl hT hu hp hpb
  have hqd : QD O Re.program (Ls ++ nonPureEntries Re.program) R0.sorts C.names
      (.FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T)))
      (.ClosureV (encParams C.names (interpParams qs (erase_all (paramTysOf T))))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs c) []
          (zip_params qs (erase_all (paramTysOf T))) c) (.Env [] [])) :=
    fun _ => ⟨gb, hokb, hfob, hck⟩
  refine ⟨?_, hqd⟩
  have := admissible_of_encChk (O := O) (R0 := R0) (Re := Re) (N := C.names) (L := Ls ++ nonPureEntries Re.program)
    (T := .FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T))) ?_ hqd
  · have he : erase (.FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T))) =
        .FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T)) := by
      simp [erase, erase_all_erase_all, erase_erase]
    rw [he] at this
    exact this
  · have he : erase (.FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T))) =
        .FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T)) := by
      simp [erase, erase_all_erase_all, erase_erase]
    rw [he]; exact hd

/-- **`EncQuantAdm`**, where the checks hold and the interpretations of the input are typed: the encoded input admits
the encodings of the interpretations of the input that aren't pure, at the types of their functions, for the oracle
that lists the interpretations of the encoded input that aren't pure next to `Ls`. -/
theorem encQuantAdm_of {O : Oracle} (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0)
    (h : unintDeclCheckP C R0 = true) (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hQS : InterpsQSkel R0) (hit : InputRead.InterpsTyped O R0)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    (O' : Oracle) (Ls : List LambdaEntry) :
    EncQuantAdm O' C R0 Re (Ls ++ nonPureEntries Re.program) := by
  intro f g us qs pts r c T hl hT hu hp hEn
  obtain ⟨hA, -, -⟩ := unintDeclCheckP_spec h (unintTyOf_mem hT)
  have hm := unintTyOf_mem hT
  obtain ⟨hmi, _, _, _, _, hie⟩ := lookup_interpretation_mem hl
  cases hie
  have ht := hit.2.2 f [] _ hm [] qs _ _ c hmi rfl
  simp only [List.zip_nil_right, Inox.Joined.tyAt_nil] at ht
  have hc := admissible_of_admitted ht.1.1
  rw [interpClosure_arrow hA] at hc
  obtain ⟨-, -, hq, -⟩ := QEquiv.closed_typed (P := R0.program) hO.toSoundRest (arrow_erase hA) hc
  exact encClosureAdm_of hi hb hpf hef hdc hUD h hIF hQS hGP O' Ls hl hT hu hq hp hEn

end Inox.BagInput
