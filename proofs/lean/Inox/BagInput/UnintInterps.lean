/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.ContractsKeeps
public import Inox.BagInput.UnintTypes
public import Inox.BagInput.UnintsPoly
public import Inox.BagInput.VarSolution
public import Inox.Joined.EraseKinds
public import Inox.Joined.KeptAdmitted
public import Inox.GuardedEnc
public import Inox.EncodesTe
public import Inox.Joined.GuardedResults
public import Inox.ClosureEncodes
public import Inox.BagInput.AnnBag
public import Inox.Joined.GuardedChecks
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
# The interpretations of the uninterpreted functions that definitions call

A solution of an input interprets its uninterpreted functions, and the interpretations are of their
types (`InputRead.InterpsTyped`). Here, the encoded input interprets them as what the encoder makes of
these interpretations (`encInterps`):

* `interpsEncodable_of`: an interpretation of the input is pure and type checks (`closed_checks`), so
  the encoder covers it (`InterpsEncodable`);
* `interp_rel`: the closure of an interpretation relates to the closure of its encoding, which is
  admissible in the encoded program;
* `encInterps_typed`: the encoded interpretations are of the types of the functions in the encoded
  input, as `InterpsTyped` asks.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-! ## The closures of interpretations -/

theorem encParams_interpParams (N : Bags.Names) : ∀ (ps : List Id) (ts : List Ty),
    encParams N (interpParams ps ts) = interpParams ps (encTys N ts)
  | [], _ => by simp [interpParams, encParams]
  | x :: ps, [] => by simp [interpParams, encParams, encTys, encTy, encParams_interpParams N ps []]
  | x :: ps, t :: ts => by simp [interpParams, encParams, encTys, encParams_interpParams N ps ts]

theorem ids_fit_interpParams : ∀ {ps : List Id} {ts : List Ty},
    erase_all (param_types (interpParams ps ts)) = ts → ids_fit_exactly ps ts = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [interpParams, param_types] at h
  | _ :: _, [], h => by simp [interpParams, param_types] at h
  | _ :: ps, _ :: ts, h => by
    simp only [interpParams, param_types, erase_all, List.cons.injEq] at h
    simp only [ids_fit_exactly]
    exact ids_fit_interpParams h.2

theorem ids_fit_of_erase : ∀ {ps : List Id} {ts : List Ty}, ids_fit_exactly ps (erase_all ts) = true →
    ids_fit_exactly ps ts = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ids_fit_exactly, erase_all] at h
  | _ :: ps, _ :: ts, h => by
    simp only [ids_fit_exactly, erase_all] at h ⊢
    exact ids_fit_of_erase h

theorem interpClosure_arrow {T : Ty} {ps : List Id} {b : Expr} (hT : isArrow T = true) :
    interpClosure T ps b = .ClosureV (interpParams ps (erase_all (paramTysOf T))) b (.Env [] []) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;> rfl

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The closure of an interpretation of the input that type checks is one that the encoder covers. -/
theorem interp_enc (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {ts : List Ty} {u : Ty} (hd : declared_type R0.sorts (.FunctionType ts u) = true)
    (hts : erase_all ts = ts) (hu : erase u = u) {qs : List Param} {b : Expr}
    (hq : erase_all (param_types qs) = ts) (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    PureEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.ctors R0.sorts R0.program gt (O.lambdas R0.program) u qs b [] [] := by
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hW := plainCheck_sort hpl
  have hck : value_checks O R0.program gt (O.lambdas R0.program) (.FunctionType ts u) (.ClosureV qs b (.Env [] [])) = true :=
    value_checks_closed hts hu hq hp (reads_declared_iff.mpr fun x t hm _ => by
      simp only [declared_type, Bool.and_eq_true, ← hq] at hd
      exact declared_types_mem _ (declared_of_erase_all _ hd.1) _ (mem_param_types hm)) hT
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  exact pureEnc_of_fit hel hfit.1 hO hgt har (fitBase_eqSorts hfit.2) hW
    (fun c s fl hm => ⟨(plainCheck_mem hpl c s fl hm).1, declared_noBagPs hW fl (plainCheck_mem hpl c s fl hm).2⟩)
    ((instances_declared hUD (declCheck_funs hdc) hgt).mono fun u h =>
      declared_noBag hW u h) hco hd hck

/-- The context without variables of an interpretation. -/
theorem interp_ctx {gt : List Inst} {ts : List Ty} {u : Ty} {qs : List Param} {b : Expr}
    (hts : erase_all ts = ts) (hu : erase u = u) (hq : erase_all (param_types qs) = ts)
    (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    PureCtx O R0.program gt (O.lambdas R0.program) u qs b [] [] [] := by
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  exact ⟨hp, rfl, rfl, by simp [ctx_bound], by simp [captured_typed], by
      simp only [bodyTy, env_subst]; exact (congrArg (type_of _ _ _ · _) hbody).trans (hT.trans (by rw [hu]))⟩

/-- The body of an interpretation of the input that type checks is one that the encoder covers. -/
theorem interp_enc_body (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {ts : List Ty} {u : Ty} (hd : declared_type R0.sorts (.FunctionType ts u) = true)
    (hts : erase_all ts = ts) (hu : erase u = u) {qs : List Param} {b : Expr}
    (hq : erase_all (param_types qs) = ts) (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    gapFree C.names (K_of C) b = true ∧
      bagsOk (K_of C) R0.program gt [] (zip_params (param_ids qs) ts) b = true := by
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  obtain ⟨hg, hbo, -⟩ := interp_enc hO h hfit hpl har hdc hUD hco hgt hd hts hu hq hp hT []
    (interp_ctx hts hu hq hp hT)
  simp only [env_subst, bagsOk] at hbo
  exact ⟨gapFree_body hg, by rwa [show append_params _ [] = _ from hbody] at hbo⟩

/-- The closure of an interpretation of the input that type checks is one that the encoder covers. It
relates to the closure of its encoding, and that one checks in the encoded program. -/
theorem interp_rel (hO : O.Sound) (hTW : O.Answered) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true) (Ls : List LambdaEntry)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {ts : List Ty} {u : Ty} (hd : declared_type R0.sorts (.FunctionType ts u) = true)
    (hts : erase_all ts = ts) (hu : erase u = u) {qs : List Param} {b : Expr}
    (hq : erase_all (param_types qs) = ts) (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    let b' := encLamBody C.names (K_of C) R0.program gt [] (zip_params (param_ids qs) ts) b
    Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
        (kindOf (K_of C) (.FunctionType ts u)) (.ClosureV qs b (.Env [] []))
        (.ClosureV (encParams C.names qs) b' (.Env [] [])) ∧
      admissible O Re.program Ls (encTy C.names (.FunctionType ts u))
        (.ClosureV (encParams C.names qs) b' (.Env [] [])) = true ∧
      QD O Re.program Ls R0.sorts C.names (.FunctionType ts u) (.ClosureV (encParams C.names qs) b' (.Env [] [])) ∧
      Encodes C.names (sigOf C) (teOf C) true (ctxKinds (K_of C) []) (.Lambda qs b)
        (.Lambda (encParams C.names qs) b') (kindOf (K_of C) (.FunctionType ts u)) false := by
  intro b'
  have hck : value_checks O R0.program gt (O.lambdas R0.program) (.FunctionType ts u) (.ClosureV qs b (.Env [] [])) = true :=
    value_checks_closed hts hu hq hp (reads_declared_iff.mpr fun x t hm _ => by
      simp only [declared_type, Bool.and_eq_true, ← hq] at hd
      exact declared_types_mem _ (declared_of_erase_all _ hd.1) _ (mem_param_types hm)) hT
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  obtain ⟨hg, hbo, Te, hTe, hF, hA⟩ := interp_enc hO h hfit hpl har hdc hUD hco hgt hd hts hu hq hp hT []
    (interp_ctx hts hu hq hp hT)
  simp only [env_subst] at hbo hF hA
  have hTl : type_of R0.program gt [] [] (.Lambda qs b) = some (.FunctionType ts u) := by
    have : type_of R0.program gt [] (bodyCtx [] [] qs) b = some u := by rw [hbody]; exact hT
    show type_of (Pin R0.funs R0.ctors R0.sorts R0.interps _ _) gt [] [] (.Lambda qs b) = _
    simp only [type_of]
    rw [show type_of (Pin R0.funs R0.ctors R0.sorts R0.interps _ _) gt [] (append_params _ []) b = some u from this]
    simp only [subst_nils, hq, hts]
  have hr := closure_rel (O := O) (P := Re.program) (R := relAt O C R0 Re) (E := fun _ => veq O R0.program)
    hF hTl hg hbo (vars := []) (vars' := []) hTe hA (fun x t _ hx => by simp [ctx_type] at hx)
  simp only [encTBs] at hr
  rw [hbody] at hr
  have hqd0 := (admHooksD_of hO hTW hok h hi hc hb hpf hef hdc hUD hIF (Ls := Ls) gt hgt).closure ts u qs b [] [] []
    _ _ [] [] hck (by simp [ctx_bound]) (by simp [captured_typed]) (by
      simp only [env_subst]
      rw [show append_params _ [] = _ from hbody]
      exact (congrArg (is_type (erase u)) hT).trans (by simp [is_type, hu])) hr (fun x v t h => by simp [lookup_var] at h)
    (fun x v h => by simp [lookup_var] at h)
    (.inl ⟨hp, rfl, rfl, hg, hbo, rfl, rfl, by
      simp only [env_subst]; rw [hbody]⟩)
  have he : erase (.FunctionType ts u) = .FunctionType ts u := by simp [erase, hts, hu]
  have ha := admissible_of_encChk (O := O) (R0 := R0) (Re := Re) (N := C.names) (L := Ls)
    (T := .FunctionType ts u) (by rw [he]; exact hd) hqd0
  rw [he] at ha
  have hlam := enc_encodes_ctx (hfit.1 gt hgt) hTl hg hbo
  rw [enc_lambda] at hlam
  refine ⟨hr, ha, hqd0, ?_⟩
  simp only [subst_nils, hq, hts, QEquiv.append_params_nil'] at hlam
  exact hlam

theorem param_types_interpParams_eq : ∀ (qs : List Id) (ts : List Ty),
    erase_all (param_types (interpParams qs ts)) = ts → erase_all ts = ts → param_types (interpParams qs ts) = ts
  | [], ts, h, _ => by simpa [interpParams, param_types] using h
  | x :: qs, [], h, _ => by simp [interpParams, param_types] at h
  | x :: qs, t :: ts, h, ht => by
    simp only [interpParams, param_types, erase_all, List.cons.injEq] at h ht
    simp only [interpParams, param_types]
    rw [param_types_interpParams_eq qs ts h.2 ht.2]

/-- **The closure of an interpretation whose body checks a refinement of its result relates to its encoding with the
refinement of the encoded input in place of the encoded check**, and the latter is admissible in the encoded program:
`p'` encodes the refinement `pp` of the input, and type checks in the encoded program. -/
theorem interp_rel_guard (hO : O.Sound) (hTW : O.Answered) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true) (Ls : List LambdaEntry)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {ts : List Ty} {u : Ty} (hd : declared_type R0.sorts (.FunctionType ts u) = true)
    (hts : erase_all ts = ts) (hu : erase u = u) {qs : List Param} {b : Expr}
    (hqt : param_types qs = ts) (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u)
    {ps xs : List Id} {y y0 : Id} {bb pp eb ep p' : Expr} {ks : List Kind} {k : Kind} {g0 : List Inst}
    (hcb : b = guardWrap ps (param_ids qs) xs y y0 bb pp)
    (heb : encLamBody C.names (K_of C) R0.program gt [] (zip_params (param_ids qs) ts) b =
      guardWrap ps (param_ids qs) xs y y0 eb ep)
    (hk : kindOf (K_of C) (.FunctionType ts u) = .fn ks k) (hqn : (param_ids qs).Nodup)
    (hpl' : ps.length = (param_ids qs).length) (hxl : xs.length = (param_ids qs).length)
    (hpq : ∀ x ∈ ps, x ∉ param_ids qs) (hxq : ∀ x ∈ xs, x ∉ param_ids qs) (hy0 : y0 ∉ param_ids qs)
    (hy0x : y0 ∉ xs)
    (hpe : Encodes C.names (sigOf C) (teOf C) true (fun x => ((y, k) :: xs.zip ks).lookup x) pp p' .bool false)
    (hg0 : instances_ok Re.program g0 g0 = true)
    (hpt : type_of Re.program g0 [] (.Param y (erase (encTy C.names u)) ::
      zip_params xs (erase_all (encTys C.names ts))) p' = some .BooleanType)
    (hfv : ∀ z, occurs_free z p' = true → z = y ∨ z ∈ xs)
    (hpp : pure_expr Re.sorts p' = true)
    (hdR : ∀ t ∈ encTys C.names ts, declared_type Re.sorts t = true) :
    Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
        (kindOf (K_of C) (.FunctionType ts u)) (.ClosureV qs b (.Env [] []))
        (.ClosureV (encParams C.names qs) (guardWrap ps (param_ids qs) xs y y0 eb p') (.Env [] [])) ∧
      admissible O Re.program Ls (encTy C.names (.FunctionType ts u))
        (.ClosureV (encParams C.names qs) (guardWrap ps (param_ids qs) xs y y0 eb p') (.Env [] [])) = true ∧
      QD O Re.program Ls R0.sorts C.names (.FunctionType ts u)
        (.ClosureV (encParams C.names qs) (guardWrap ps (param_ids qs) xs y y0 eb p') (.Env [] [])) := by
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hq : erase_all (param_types qs) = ts := by rw [hqt, hts]
  obtain ⟨-, -, hqd, hlam⟩ := interp_rel hO hTW hok h hi hc hfit hpl har hdc hUD hco hIF hb hpf hef Ls hgt hd hts hu hq hp hT
  rw [heb, hk] at hlam
  rw [hcb] at hlam
  have hkl : ks.length = (param_ids qs).length := by
    have e : kindOf (K_of C) (.FunctionType ts u) = .fn (kindsOf (K_of C) ts) (kindOf (K_of C) u) := rfl
    rw [hk] at e; cases e
    rw [kindsOf_length, ← hqt, length_param_ids_types]
  have hlam' := encodes_lambda_guardSwap (hfit.1 gt hgt).flatFns (fun x => by simp [ctxKinds, ctx_type]) hlam rfl hqn hkl hpl' hxl
    hpq hxq hy0 hy0x hpe
  rw [← hcb] at hlam'
  rw [← hk] at hlam'
  obtain ⟨-, -, -, hcmp⟩ := closureFit_nil_of hel (hfit.1 gt hgt) hO
  have hpok : (param_types qs).all (K_of C).paramOk = true := by
    simp only [declared_type, Bool.and_eq_true, ← hqt] at hd
    exact List.all_eq_true.2 fun t ht => Bool.and_eq_true_iff.2
      ⟨paramTyOk_declared har t (declared_types_mem _ hd.1 _ ht), keyOk_declared har t (declared_types_mem _ hd.1 _ ht)⟩
  have hr := lambda_closure_rel (O := O) (P := Re.program) (R := relAt O C R0 Re) (E := fun _ => veq O R0.program)
    hlam' (vars := []) (vars' := []) (tysAt_nil (C := C) hO C.names fun _ h => h) (fun hca => by
      have hks : kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types qs))) = kindsOf (K_of C) ts := by
        simp only [env_subst, subst_nils, hq, hts]
      have := hcmp qs hpok
      rw [hks] at this
      exact this hca)
    (fun x kx hx _ => by simp [ctxKinds, ctx_type] at hx)
  have he : erase (.FunctionType ts u) = .FunctionType ts u := by simp [erase, hts, hu]
  have hqd' : QD O Re.program Ls R0.sorts C.names (.FunctionType ts u)
      (.ClosureV (encParams C.names qs) (guardWrap ps (param_ids qs) xs y y0 eb p') (.Env [] [])) := fun hd1 => by
    obtain ⟨g, hg, hf, hvc⟩ := hqd hd1
    rw [he, heb] at hvc
    rw [he]
    have hpb : pure_expr (program_sorts Re.program) eb = true := by
      have hF := progFit_of hb hpf hef
      have hgtd := instances_declared hUD (declCheck_funs hdc) hgt
      have hds : declared_types R0.sorts ts = true := by
        simp only [declared_type, Bool.and_eq_true] at hd; exact hd.1
      have hpe0 : pure_expr (program_sorts Re.program)
          (encLamBody C.names (K_of C) R0.program gt [] (zip_params (param_ids qs) ts) b) = true :=
        pure_encLamBody hF.declEnc (fun t ht => declared_erase _ _ ht)
        (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
          (fun x u h => by simp [ctx_type] at h) hc he hT) (ctxDeclared_zip hds) hp
        (pure_enc (sub := []) hF.declEnc (fun t ht => declared_erase _ _ ht)
          (fun x u h => by simp [ctx_type] at h)
          (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
            (fun x u h => by simp [ctx_type] at h) hc he hT) _ _
          (ctxDeclared_zip hds) hp)
      rw [heb, pure_guardWrap, Bool.and_eq_true] at hpe0
      exact hpe0.1
    refine ⟨g ++ g0, instances_ok_append hg hg0 hf, ?_, ?_⟩
    · exact funsOk_of_ok (instances_ok_append hg hg0 hf)
    · simp only [encTy] at hvc ⊢
      refine value_checks_guardSwap hO.toSoundRest hvc hg hf hg0 (param_ids_encParams _ _) hqn hpl' hxl hpq hxq hy0 hy0x
        ?_ hfv hpb hpp ?_
      · rw [param_types_encParams, subst_nils, erase_all_erase_all, hqt, hpt]; simp [is_type]
      · rw [param_types_encParams, hqt]; exact hdR
  exact ⟨hr, admissible_of_encChk (by rw [he]; exact hd) hqd' |> fun ha => by rw [he] at ha; exact ha, hqd'⟩

end

/-! ## The interpretations of the encoded input -/

/-- The oracle's lambdas of the input `R0` have pure bodies. -/
def _root_.Inox.Semantics.Oracle.LamsPure (O : Oracle) (R0 : InputRead) : Prop :=
  ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas R0.program) = true → pure_expr R0.sorts b = true

/-- Whether the values of the type `T` of the kind `k` have encodings of the type `T'`, where the variables `Γ` are in
scope, with the sorts `F` (`refTyCheck`), at the types of elements of the coverage. -/
def interpTyCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) (Γ : List (Id × Kind)) (T T' : Ty)
    (k : Kind) : Bool :=
  refTyCheck C F (encInsts C F (detInsts C R0.program Re.program) R0.program Re.program C.elems)
    (detInsts C R0.program Re.program) C.elems [] false false Γ T T' k

/-- The variables in scope in the results of functions of the type `T`, of the type `T'` in the encoding, whose parameters
have the kinds `ks`: the parameters of a dependent type, which the encoder doesn't rename. -/
def resScope : Ty → Ty → List Kind → Option (List (Id × Kind))
  | .FunctionType _ _, .FunctionType _ _, _ => some []
  | .PiType ps _, .PiType ps' _, ks => if param_ids ps' = param_ids ps then some ((param_ids ps).zip ks) else none
  | _, _, _ => none

/-- Whether the results of the encodings of the functions of the type `T` of the kind `k` are of the result of `T'` at all
arguments that type check without refinements (`ResultsRefined`), as those of these functions are of the result of `T`: the
encoded program types values of the types of the arguments without refinements, which are encodings, and the results have
encodings of the type of the result (`interpTyCheck`). -/
def resultsRefCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) (T T' : Ty) (k : Kind) : Bool :=
  !C.sig.asms && (erase_all (paramTysOf T')).all (argTyOk Re.ctors Re.sorts) &&
    match k with
    | .fn ks k' =>
      argFnTyCheck C false (argSorts C) (.TupleType (erase_all (paramTysOf T))) (.tuple ks) &&
        match resScope T T' ks with
        | some Γ => interpTyCheck C F R0 Re Γ (resTyOf T) (resTyOf T') k'
        | none => false
    | _ => false

/-- Whether the uninterpreted function `f` of the input, of the type `T'` in the encoded input `Re`, has
a type of functions, dependent or not, of the sorts of the input, whose values have encodings of the type `T'`
(`interpTyCheck`, with the sorts `F`). Under total functions, `ResultsRefined` asks for typed
results also where the arguments break the refinements or the invariants of their types: the results or all arguments
are of types without these, or `resultsRefCheck` holds. -/
def unintCallOk (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) (f : Id) (T' : Ty) : Bool :=
  match unintTyOf R0 f with
  | some T =>
    isArrow T && isArrow T' && declared_type R0.sorts (erase T) && tidyFree (keptAt C.names C.sig.sig) T &&
      (match pkind C [] (erase T) with
        | some k => interpTyCheck C F R0 Re [] T T' k &&
          (!Re.total || argTyOk Re.ctors Re.sorts (resTyOf T') || (match T' with
            | .FunctionType ts _ => ts.all (argTyOk Re.ctors Re.sorts)
            | _ => false) || resultsRefCheck C F R0 Re T T' k || guardCheck C R0 Re f)
        | none => false)
  | none => false

/-- The bases of the types of results of contracts next to uninterpreted functions: those of
`bagBaseCheck`, and types without refinements of `foPosTyCheck`, with the sorts `F`, and their
encodings. -/
def resultBaseCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (T T' : Ty) (k : Kind) : Bool :=
  bagBaseCheck C T T' k || tyEq (erase T) T && tyEq T' (encTy C.names T) && foPosTyCheck C F C.elems T k &&
    tidyFree (keptAt C.names C.sig.sig) T

/-- The encoded input doesn't declare the functions that drop the keys of multiplicity 0 from the encodings of bags
as uninterpreted functions: the checker interprets them, and their typing is not asked of the interpretations. -/
def dropUndeclared (C : Coverage) (Re : InputRead) : Bool :=
  match C.plain.sig.drop with
  | some (w, d) => Re.unintTys.all fun p => p.1 != w && p.1 != d
  | none => true

theorem dropUndeclared_spec {C : Coverage} {Re : InputRead} (h : dropUndeclared C Re = true) {f : Id}
    {tparams : List Id} {T : Ty} (hm : (f, tparams, T) ∈ Re.unintTys) {us : List Ty} {ps : List Id}
    {pts : List Ty} {r : Ty} {b : Expr}
    (hd : Interpretation.Interpretation f us ps pts r b ∈ dropInterpsOf C.names C.plain.sig) : False := by
  unfold dropInterpsOf at hd
  unfold dropUndeclared at h
  split at hd
  · next w d hS =>
    rw [hS] at h
    have h := List.all_eq_true.1 h _ hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Inox.Bags.dropInterps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hd
    obtain ⟨T, -, e | e⟩ := hd <;>
      simp only [Inox.Bags.walkInterp, Inox.Bags.dropInterp, Interpretation.Interpretation.injEq] at e
    · exact h.1 e.1
    · exact h.2 e.1
  · cases hd

/-- The encoded input declares the uninterpreted function `p.1` with type parameters at the type
parameters of the input and at the encoding of its type there, without refinements. -/
def genUnintOk (C : Coverage) (R0 : InputRead) (p : Id × List Id × Ty) : Bool :=
  match unintTyAt R0 p.1 with
  | some (xs, T) => xs == p.2.1 && isArrow T && tyEq p.2.2 (encTy C.names (erase T))
  | none => false

/-- Whether the encoding of an interpretation of the input at the type `T` is of the type `T'` that the encoded input
declares, with refined results where the encoded input is total: `unintCallOk` at an instance of an uninterpreted
function with type parameters, without guards. -/
def genInstOk (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) (T T' : Ty) : Bool :=
  isArrow T && isArrow T' && declared_type R0.sorts (erase T) && tidyFree (keptAt C.names C.sig.sig) T &&
    match pkind C [] (erase T) with
    | some k => interpTyCheck C F R0 Re [] T T' k &&
      (!Re.total || argTyOk Re.ctors Re.sorts (resTyOf T') || (match T' with
        | .FunctionType ts _ => ts.all (argTyOk Re.ctors Re.sorts)
        | _ => false) || resultsRefCheck C F R0 Re T T' k)
    | none => false

theorem genInstOk_spec {C : Coverage} {F : List (Id × List Ty × Kind)} {R0 Re : InputRead} {T T' : Ty}
    (h : genInstOk C F R0 Re T T' = true) : isArrow T = true ∧ isArrow T' = true ∧
      declared_type R0.sorts (erase T) = true ∧ tidyFree (keptAt C.names C.sig.sig) T = true ∧
      interpTyCheck C F R0 Re [] T T' (Encoded.kindOf (K_of C) (erase T)) = true ∧
      (Re.total = true → argTyOk Re.ctors Re.sorts (resTyOf T') = true ∨
        (∃ ts u, T' = .FunctionType ts u ∧ ∀ t ∈ ts, argTyOk Re.ctors Re.sorts t = true) ∨
        resultsRefCheck C F R0 Re T T' (Encoded.kindOf (K_of C) (erase T)) = true) := by
  unfold genInstOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  split at h5
  on_goal 2 => cases h5
  next k hk =>
  rw [← pkind_kind C _ _ hk] at h5
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h5
  refine ⟨h1, h2, h3, h4, h5.1, fun ht => ?_⟩
  rcases h5.2 with ((h | h) | h) | h
  · rw [ht] at h; cases h
  · exact .inl h
  · split at h
    · exact .inr (.inl ⟨_, _, rfl, List.all_eq_true.1 h⟩)
    · cases h
  · exact .inr (.inr h)

/-- The instance of the uninterpreted function `f` with type parameters at the type arguments `tps`: its type in the
input at these, declared, and the instance of its declaration in the encoded input at their encodings, which the
encoding of the interpretation there is of (`genInstOk`). -/
def genInstAt (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) (f : Id) (tps : List Ty) : Bool :=
  match unintTyAt R0 f with
  | some (xs, T) => declared_types R0.sorts tps &&
    genInstOk C F R0 Re (tyAt (xs.zip tps) T) (tyAt (xs.zip (encTys C.names tps)) (encTy C.names (erase T)))
  | none => false

/-- The lists of `n` elements of `l`. -/
def tuplesOf {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => l.flatMap fun a => (tuplesOf l n).map (a :: ·)

theorem mem_tuplesOf {α : Type} {l : List α} : ∀ {n : Nat} {xs : List α}, xs.length = n → (∀ x ∈ xs, x ∈ l) →
    xs ∈ tuplesOf l n
  | 0, [], _, _ => by simp [tuplesOf]
  | n + 1, x :: xs, hl, hm => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [tuplesOf, List.mem_flatMap, List.mem_map]
    exact ⟨x, hm x (.head _), xs, mem_tuplesOf hl fun y hy => hm y (.tail _ hy), rfl⟩

/-- **The instances of the uninterpreted functions with type parameters below `top C`** are of the declarations of
the encoded input (`genInstAt`), at the types of each list of elements of the coverage that are without bags of the
encoder; and those of the input aren't declared without type parameters too. The interpretations of the input are
those of a solution, which the checker doesn't see, so the check is of the instances of the coverage. -/
def genBelowCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) : Bool :=
  C.sig.unint.all fun u => match unintTParams C u.1 with
    | some xs => (unintTyOf R0 u.1).isNone && (tuplesOf (List.range (top C)) xs.length).all fun is =>
      !noBags C.names (is.map (elemTy C.elems)) || genInstAt C F R0 Re u.1 (is.map (elemTy C.elems))
    | none => true

/-- The half of `CovEnc` that typing encoded closures uses: the encoding of `T` is `T'` without refinements, and what
relates to a value of `T`, where the variables `Γ` have values that relate, and is tidy is of `T'`. Unlike `CovEnc`
it doesn't ask that values of `T` have encodings, which `FnsForward` gives only at the types of functions of the
tables of the coverage. -/
def CovPair (O1 : Oracle) (C : Coverage) (R0 Re : InputRead) (Γ : List (Id × Kind)) (T T' : Ty) (k : Kind) : Prop :=
  erase T' = encTy C.names (erase T) ∧ ∀ vars vars' v v',
    VarsRel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) Γ vars vars' →
    RelA O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) (erase T) k v v' →
    Tidy O1 Re.program C.names (keptAt C.names (sigOf C)) T v' → O1.has_type R0.program (.Env [] vars) v T = true →
      O1.has_type Re.program (.Env [] vars') v' T' = true

theorem CovEnc.covPair {O1 : Oracle} {C : Coverage} {R0 Re : InputRead} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}
    (h : CovEnc O1 C R0 Re none false Γ T T' k) : CovPair O1 C R0 Re Γ T T' k :=
  ⟨h.erased, fun vars vars' v v' => RefEnc.pair h rfl vars vars' v v'⟩

/-- The premises of an instance of the uninterpreted function `f` with the type parameters `xs`, of the type `T` in
the input, at the elements `is` of which one is past the coverage, where `sigOf C` has an entry from `polyUnint`. -/
def PastInst (C : Coverage) (R0 : InputRead) (f : Id) (xs : List Id) (T : Ty) (is : List Nat) : Prop :=
  unintTParams C f = some xs ∧ unintTyAt R0 f = some (xs, T) ∧ is.length = xs.length ∧ (∃ i ∈ is, top C ≤ i) ∧
    ((sigOf C).unint f is).isSome = true ∧ noBags C.names (is.map (elemsAt C)) = true

/-- **The instances of the uninterpreted functions with type parameters past `top C` are at declared types**, of
types without bags that the encoding needs to be tidy. No table lists their types, so `genBelowCheck` can't
enumerate them, and `polyUnint` gives instances at every type without bags, most of which the input doesn't
declare: this part is to come from restricting `polyUnint`. -/
def GenPastDecl (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f xs T is, PastInst C R0 f xs T is → declared_types R0.sorts (is.map (elemsAt C)) = true ∧
    tidyFree (keptAt C.names C.sig.sig) (tyAt (xs.zip (is.map (elemsAt C))) T) = true

/-- **The instances of the uninterpreted functions with type parameters past `top C` encode to the instances of
their declarations in the encoded input**, under the oracle `O1`, at the kinds of the instances. The instance at the
elements of the type parameters themselves, below `top C`, is the declaration, which `genBelowCheck` checks; this is
to come from substituting the elements `is` for those (`CovEnc.subst`). -/
def GenPastEnc (O1 : Oracle) (C : Coverage) (R0 Re : InputRead) : Prop :=
  ∀ f xs T is, PastInst C R0 f xs T is →
    CovPair O1 C R0 Re [] (tyAt (xs.zip (is.map (elemsAt C))) T)
      (tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase T)))
      (Encoded.kindOf (K_of C) (erase (tyAt (xs.zip (is.map (elemsAt C))) T)))

/-- **The results of the encoded instances past `top C` are refined**, where the encoded input is total: those of
the closures that relate to closures of the instance in the input whose results are refined. -/
def GenPastRes (O O1 : Oracle) (C : Coverage) (R0 Re : InputRead) : Prop :=
  ∀ f xs T is, PastInst C R0 f xs T is → Re.total = true → ∀ {ps : List Param} {b : Expr} {f' : Value},
    RelA O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
      (erase (tyAt (xs.zip (is.map (elemsAt C))) T))
      (Encoded.kindOf (K_of C) (erase (tyAt (xs.zip (is.map (elemsAt C))) T))) (.ClosureV ps b (.Env [] [])) f' →
    FunTyped O1 Re (tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase T))) f' →
    ResultsRefined O R0 (tyAt (xs.zip (is.map (elemsAt C))) T) (.ClosureV ps b (.Env [] [])) →
      ResultsRefined O1 Re (tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase T))) f'

/-- Where the input has no uninterpreted functions with type parameters (`unintDeclCheck`), there are no instances
past `top C`. -/
theorem not_pastInst {C : Coverage} {R0 : InputRead} (hud : unintDeclCheck C R0 = true) {f : Id} {xs : List Id}
    {T : Ty} {is : List Nat} (h : PastInst C R0 f xs T is) : False :=
  absurd (unintDeclCheck_spec hud (unintTyAt_mem h.2.1)).1 (unintTParams_ne_nil h.1)

/-- **An instance that the encoder interprets is of the declaration of the encoded input**, below `top C` by
`genBelowCheck`, or past it, at declared types (`GenPastDecl`). -/
theorem genInst_of_keep {C : Coverage} {F : List (Id × List Ty × Kind)} {R0 Re : InputRead}
    (hat : unintsAtCheck C R0 = true) (hgb : genBelowCheck C F R0 Re = true) (hgd : GenPastDecl C R0) {f : Id}
    {tps : List Ty} (hk : genKeep C R0 f tps = true) :
    ∃ xs T, unintTyAt R0 f = some (xs, T) ∧ xs.length = tps.length ∧ declared_types R0.sorts tps = true ∧
      (genInstOk C F R0 Re (tyAt (xs.zip tps) T) (tyAt (xs.zip (encTys C.names tps)) (encTy C.names (erase T))) = true ∨
        ∃ is, tps = is.map (elemsAt C) ∧ PastInst C R0 f xs T is ∧
          tidyFree (keptAt C.names C.sig.sig) (tyAt (xs.zip tps) T) = true) := by
  obtain ⟨xs, ys, T, hys, hT, -, hl, hnb, is, rfl, hsome⟩ := genKeep_spec hk
  obtain ⟨T', hT', -⟩ := unintTParams_tyAt hat hys
  rw [hT] at hT'
  cases hT'
  have hil : is.length = xs.length := by rw [hl, List.length_map]
  by_cases hb : ∃ i ∈ is, top C ≤ i
  · have hp : PastInst C R0 f xs T is := ⟨hys, hT, hil, hb, hsome, hnb⟩
    obtain ⟨hd, htf⟩ := hgd f xs T is hp
    exact ⟨xs, T, hT, by rw [hl], hd, .inr ⟨is, rfl, hp, htf⟩⟩
  · have hlt : ∀ i ∈ is, i < top C := fun i hi => by
      by_contra hc; exact hb ⟨i, hi, by omega⟩
    have he : is.map (elemsAt C) = is.map (elemTy C.elems) :=
      List.map_congr_left fun i hi => elemsAt_lt (hlt i hi)
    obtain ⟨e, hme, rfl⟩ := unintTParams_mem hys
    have h := List.all_eq_true.1 hgb _ hme
    simp only [hys, Bool.and_eq_true, List.all_eq_true] at h
    have h2 := h.2 is (mem_tuplesOf hil fun i hi => List.mem_range.2 (hlt i hi))
    rw [he] at hnb ⊢
    have hg : genInstAt C F R0 Re e.1 (is.map (elemTy C.elems)) = true := by simpa [hnb] using h2
    simp only [genInstAt, hT, Bool.and_eq_true] at hg
    exact ⟨xs, T, hT, by simp [hl], hg.1, .inl hg.2⟩

/-- Whether the uninterpreted functions of the encoded input are those of merges of maps, whose
interpretations are typed, and the ones of the coverage, whose encodings are (`unintCallOk`), or are the
declarations of the input at the encodings of their types where they have type parameters (`genUnintOk`),
and the functions that drop the keys of multiplicity 0 aren't among them. -/
def unintInterpsCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) : Bool :=
  Re.contracts.all (keepContract C R0 Re (some (resultBaseCheck C F))) && typesBelow C C.elems &&
    (unintsAtCheck C R0 && genBelowCheck C F R0 Re) &&
    C.sig.unint.all (fun u => Re.unintTys.any fun p => p.1 == u.1 &&
      (p.2.1.isEmpty || (unintTParams C u.1).isSome)) &&
    Re.unintTys.all (fun p => (!p.2.1.isEmpty ||
      C.sig.unint.any (fun u => u.1 == p.1) && unintCallOk C F R0 Re p.1 p.2.2) &&
      ((unintTParams C p.1).isNone || genUnintOk C R0 p)) &&
    ((mergeInterps C.plain.sig Re).all (fun | .Interpretation _ tps _ _ _ _ => !tps.isEmpty) &&
      dropUndeclared C Re) &&
    mergesTypedCheck (mergeWideOf C R0) Re (mergeInterps C.plain.sig Re)

/-- What `unintCallOk` says of the type of an uninterpreted function. -/
theorem unintCallOk_spec {C : Coverage} {F : List (Id × List Ty × Kind)} {R0 Re : InputRead} {f : Id} {T' : Ty}
    (h : unintCallOk C F R0 Re f T' = true) : ∃ T, unintTyOf R0 f = some T ∧ isArrow T = true ∧ isArrow T' = true ∧
      declared_type R0.sorts (erase T) = true ∧ tidyFree (keptAt C.names C.sig.sig) T = true ∧
      interpTyCheck C F R0 Re [] T T' (Encoded.kindOf (K_of C) (erase T)) = true ∧
      (Re.total = true → argTyOk Re.ctors Re.sorts (resTyOf T') = true ∨
        (∃ ts u, T' = .FunctionType ts u ∧ ∀ t ∈ ts, argTyOk Re.ctors Re.sorts t = true) ∨
        resultsRefCheck C F R0 Re T T' (Encoded.kindOf (K_of C) (erase T)) = true ∨
        guardCheck C R0 Re f = true) := by
  unfold unintCallOk at h
  split at h
  on_goal 2 => cases h
  next T hT =>
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  split at h5
  on_goal 2 => cases h5
  next k hk =>
  rw [← pkind_kind C _ _ hk] at h5
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h5
  refine ⟨T, hT, h1, h2, h3, h4, h5.1, fun ht => ?_⟩
  rcases h5.2 with (((h | h) | h) | h) | h
  · rw [ht] at h; cases h
  · exact .inl h
  · split at h
    · exact .inr (.inl ⟨_, _, rfl, List.all_eq_true.1 h⟩)
    · cases h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead} {F : List (Id × List Ty × Kind)}

/-- An uninterpreted function of the coverage has an interpretation in the input, whose closure has
parameters of the types of the function, and whose body the encoder covers. -/
theorem interp_of (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    (hit : InputRead.InterpsTyped O R0) (hL : O.LamsPure R0) {f : Id} {T : Ty}
    (hT : unintTyOf R0 f = some T) (hA : isArrow T = true)
    (hd : declared_type R0.sorts (erase T) = true) :
    ∃ ps pts r b, lookup_interpretation R0.interps f [] = .Ok (.Interpretation f [] ps pts r b) ∧
      erase_all (param_types (interpParams ps (erase_all (paramTysOf T)))) = erase_all (paramTysOf T) ∧
      InterpEncodable C R0 T ps b (interpInsts C R0 T ps b) ∧
      O.has_type R0.program (.Env [] []) (interpClosure T ps b) T = true ∧
      (R0.total = true → ResultsRefined O R0 T (interpClosure T ps b)) := by
  have hm := unintTyOf_mem hT
  obtain ⟨ps0, _, _, b0, hm0⟩ := hit.2.1 f _ hm
  obtain ⟨ps, pts, r, b, hl⟩ := lookup_interpretation_of_mem hm0
  have ht := hit.2.2 f [] _ hm [] ps _ _ b (lookup_interpretation_mem hl).1 rfl
  simp only [List.zip_nil_right, Inox.Joined.tyAt_nil] at ht
  have hc := admissible_of_admitted ht.1.1
  rw [interpClosure_arrow hA] at hc
  obtain ⟨gt, hgt, hq, hp, hty⟩ := QEquiv.closed_checks (P := R0.program) hO.toSoundRest hL (arrow_erase hA) hc
  rw [param_ids_interpParams] at hty
  obtain ⟨hg, hbo⟩ := interp_enc_body hO h hfit hpl har hdc hUD hco hgt (by rw [← arrow_erase hA]; exact hd)
    (erase_all_erase_all _) (erase_erase _) hq hp (by rw [param_ids_interpParams]; exact hty)
  rw [param_ids_interpParams] at hbo
  exact ⟨ps, pts, r, b, hl, hq, interpInsts_spec (gt := gt) ⟨hgt, hp, hty, hg, hbo⟩, ht.2⟩

theorem isArrow_tyAt {σ : List (Id × Ty)} {T : Ty} (h : isArrow T = true) : isArrow (tyAt σ T) = true := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at h <;> rfl

/-- A type of functions at declared type arguments is declared, where the type is. -/
theorem declared_type_tyAt {sorts : List ADTSort} {tparams : List Id} {T : Ty} {tps : List Ty} (hA : isArrow T = true)
    (hd : declared_type sorts (erase T) = true) (hds : declared_types sorts tps = true) :
    declared_type sorts (erase (tyAt (tparams.zip tps) T)) = true := by
  have hA' : isArrow (tyAt (tparams.zip tps) T) = true := isArrow_tyAt hA
  have hσ := zip_lookup_erase_all tparams tps
  rw [arrow_erase hA', paramTys_tyAt hσ hA, resTy_tyAt hσ hA]
  rw [arrow_erase hA] at hd
  simp only [declared_type, Bool.and_eq_true] at hd ⊢
  have hs : ∀ x u, ctx_type (zip_params tparams (erase_all tps)) x = some u → declared_type sorts u = true :=
    fun x u hx => declared_types_mem _ (declared_erase_all _ _ hds) u (ctx_type_zip_memT hx)
  refine ⟨?_, ?_⟩
  · rw [← Inox.QEquiv.subst_erase_all]; exact declared_subst_types hs _ hd.1
  · rw [← Inox.QEquiv.subst_erase]; exact declared_subst hs _ hd.2

/-- The encoding of a type of functions without refinements is a type of functions. -/
theorem isArrow_encTy_erase {N : Bags.Names} {T : Ty} (h : isArrow T = true) : isArrow (encTy N (erase T)) = true := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at h <;> simp [erase, encTy, isArrow]

/-- **An interpretation of an uninterpreted function with type parameters at declared type arguments is
one that the encoder covers**, at the type of the function at these, where the type is declared. -/
theorem interpEncodable_gen (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    (hit : InputRead.InterpsTyped O R0) (hL : O.LamsPure R0) {f : Id} {tparams : List Id} {T : Ty}
    {tps : List Ty} {ps : List Id} {pts : List Ty} {r : Ty} {b : Expr} (hm : (f, tparams, T) ∈ R0.unintTys)
    (hA : isArrow T = true) (hd : declared_type R0.sorts (erase T) = true)
    (hds : declared_types R0.sorts tps = true) (hlen : tparams.length = tps.length)
    (hmi : Interpretation.Interpretation f tps ps pts r b ∈ R0.interps) :
    ids_fit_exactly ps (paramTysOf (tyAt (tparams.zip tps) T)) = true ∧
      declared_types R0.sorts (erase_all (paramTysOf (tyAt (tparams.zip tps) T))) = true ∧
      InterpEncodable C R0 (tyAt (tparams.zip tps) T) ps b (interpInsts C R0 (tyAt (tparams.zip tps) T) ps b) := by
  have hA' : isArrow (tyAt (tparams.zip tps) T) = true := isArrow_tyAt hA
  have hd' := declared_type_tyAt (tparams := tparams) hA hd hds
  have ht := hit.2.2 f tparams T hm tps ps pts r b hmi hlen
  have hc := ht.1.1
  rw [interpClosure_arrow hA'] at hc
  obtain ⟨gt, hgt, hq, hp, hty⟩ := QEquiv.closed_checks (P := R0.program) hO.toSoundRest hL (arrow_erase hA') (admissible_of_admitted hc)
  rw [param_ids_interpParams] at hty
  obtain ⟨hg, hbo⟩ := interp_enc_body hO h hfit hpl har hdc hUD hco hgt (by rw [← arrow_erase hA']; exact hd')
    (erase_all_erase_all _) (erase_erase _) hq hp (by rw [param_ids_interpParams]; exact hty)
  rw [param_ids_interpParams] at hbo
  refine ⟨ids_fit_of_erase (ids_fit_interpParams hq), ?_, interpInsts_spec (gt := gt) ⟨hgt, hp, hty, hg, hbo⟩⟩
  rw [arrow_erase hA'] at hd'
  simp only [declared_type, Bool.and_eq_true] at hd'
  exact hd'.1

/-- **The interpretations of the uninterpreted functions with type parameters are pure and typed**
(`InterpsEncodableG`), where they are typed and those that the encoder keeps are at declared type
arguments (`hds`). -/
theorem interpsEncodableG_of (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hat : unintsAtCheck C R0 = true)
    (hds : ∀ f tps ps pts r b, Interpretation.Interpretation f tps ps pts r b ∈ R0.interps → genKeep C R0 f tps = true →
      declared_types R0.sorts tps = true)
    (hit : InputRead.InterpsTyped O R0) (hL : C.sig.unint ≠ [] → O.LamsPure R0)
    (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true) : InterpsEncodableG C R0 := by
  intro f xs T tps ps pts r b hx hT hk hmi
  obtain ⟨e, he, rfl⟩ := unintTParams_mem hx
  have hne : C.sig.unint ≠ [] := List.ne_nil_of_mem he
  have hck := List.all_eq_true.1 hat _ he
  simp only [Bool.and_eq_true, hx, unintGenCheck, hT] at hck
  obtain ⟨-, ⟨-, ⟨⟨⟨⟨⟨-, hA⟩, hd⟩, -⟩, -⟩, -⟩⟩, -⟩ := hck
  have hlen : xs.length = tps.length := by
    obtain ⟨xs', -, T', -, hT', -, hl, -⟩ := genKeep_spec hk
    rw [hT] at hT'
    cases hT'
    exact hl
  obtain ⟨h1, h2, h3⟩ := interpEncodable_gen hO h hfit hpl har hdc hUD (hco hne) hit (hL hne) (unintTyAt_mem hT) hA hd
    (hds _ _ _ _ _ _ hmi hk) hlen hmi
  exact ⟨h1, h2, _, h3⟩


/-- What `unintInterpsCheck` says of each uninterpreted function of the coverage. -/
theorem unintInterpsCheck_unint (hck : unintInterpsCheck C F R0 Re = true) {f : Id} {is : List Nat}
    {ks : List Kind} {k : Kind} (hnt : unintTParams C f = none) (hm : (f, is, ks, k) ∈ C.sig.unint) :
    is = [] ∧ ∃ T', (f, [], T') ∈ Re.unintTys ∧ unintCallOk C F R0 Re f T' = true := by
  have hat : unintsAtCheck C R0 = true := by
    simp only [unintInterpsCheck, Bool.and_eq_true] at hck; exact hck.1.1.1.1.2.1
  have h1 : is = [] := by
    have h := List.all_eq_true.1 hat _ hm
    simp only [hnt, Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.2.1
  simp only [unintInterpsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hck
  obtain ⟨⟨⟨⟨⟨-, -⟩, hu⟩, hp⟩, -⟩, -⟩ := hck
  obtain ⟨⟨g, tp, T'⟩, hg, rfl, htp⟩ := hu _ hm
  simp only [hnt, Option.isSome_none, Bool.false_eq_true, or_false] at htp
  subst htp
  refine ⟨h1, T', hg, ?_⟩
  rcases (hp _ hg).1 with h2 | h2
  · simp at h2
  · exact h2.2

/-- An uninterpreted function of the coverage with type parameters isn't declared without them in the input. -/
theorem unintTyOf_gen (hck : unintInterpsCheck C F R0 Re = true) {f : Id} {xs : List Id}
    (hx : unintTParams C f = some xs) : unintTyOf R0 f = none := by
  have hgb : genBelowCheck C F R0 Re = true := by
    simp only [unintInterpsCheck, Bool.and_eq_true] at hck; exact hck.1.1.1.1.2.2
  obtain ⟨e, he, rfl⟩ := unintTParams_mem hx
  have h := List.all_eq_true.1 hgb _ he
  simp only [hx, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1

/-- **The encoded input declares an uninterpreted function with type parameters** at the type
parameters of the input and the encoding of its type there, without refinements, in each of its
declarations, of which it has one. -/
theorem genDecl_of (hck : unintInterpsCheck C F R0 Re = true) {f : Id} {tps : List Ty}
    (hk : genKeep C R0 f tps = true) : ∃ xs T, unintTyAt R0 f = some (xs, T) ∧ xs ≠ [] ∧
      xs.length = tps.length ∧ noBags C.names tps = true ∧ isArrow T = true ∧
      (∀ tparams T', (f, tparams, T') ∈ Re.unintTys → tparams = xs ∧ T' = encTy C.names (erase T)) ∧
      ∃ T', (f, xs, T') ∈ Re.unintTys := by
  simp only [unintInterpsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨-, -⟩, hu⟩, hp⟩, -⟩, -⟩ := hck
  obtain ⟨xs, ys, T, hys, hT, hxs, hlen, hnb, -⟩ := genKeep_spec hk
  have hall : ∀ tparams T', (f, tparams, T') ∈ Re.unintTys → tparams = xs ∧ T' = encTy C.names (erase T) ∧
      isArrow T = true := fun tparams T' hm => by
    have h := (hp _ hm).2
    simp only [hys, Option.isNone_some, Bool.false_eq_true, false_or, genUnintOk, hT, Bool.and_eq_true,
      beq_iff_eq] at h
    exact ⟨h.1.1.symm, tyEq_eq h.2, h.1.2⟩
  obtain ⟨e, he, rfl⟩ := unintTParams_mem hys
  obtain ⟨⟨g, tparams, T'⟩, hm, rfl, -⟩ := hu _ he
  obtain ⟨rfl, -, hA⟩ := hall _ _ hm
  exact ⟨tparams, T, hT, hxs, hlen, hnb, hA, fun a b h => ⟨(hall a b h).1, (hall a b h).2.1⟩, _, hm⟩

/-- The interpretations of the input that are typed are those that the encoder covers. -/
theorem interpsEncodable_of (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hck : unintInterpsCheck C F R0 Re = true) (hit : InputRead.InterpsTyped O R0) (hL : C.sig.unint ≠ [] → O.LamsPure R0)
    (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true) :
    InterpsEncodable C R0 := by
  intro f is ks k hm T hT
  cases hnt : unintTParams C f with
  | some xs => rw [unintTyOf_gen hck hnt] at hT; cases hT
  | none =>
  obtain ⟨-, T', -, hT'⟩ := unintInterpsCheck_unint hck hnt hm
  obtain ⟨T1, hT1, hA, -, hd, -⟩ := unintCallOk_spec hT'
  rw [hT] at hT1
  cases hT1
  obtain ⟨ps, pts, r, b, hl, hq, he, -⟩ := interp_of hO h hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hm)) hit
    (hL (List.ne_nil_of_mem hm)) hT hA hd
  exact ⟨ps, pts, r, b, _, hl, ids_fit_of_erase (ids_fit_interpParams hq), he⟩

theorem dropInterpsOf_names {N : Inox.Bags.Names} {S : CSig} {g : Id} {us : List Ty} {ps : List Id} {pts : List Ty}
    {rt : Ty} {body : Expr} (h : Interpretation.Interpretation g us ps pts rt body ∈ dropInterpsOf N S) :
    ∃ w d, S.drop = some (w, d) ∧ (g = w ∨ g = d) := by
  unfold dropInterpsOf at h
  split at h
  · next w d hS =>
    simp only [Inox.Bags.dropInterps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨T, -, e | e⟩ := h <;>
      simp only [Inox.Bags.walkInterp, Inox.Bags.dropInterp, Interpretation.Interpretation.injEq] at e
    · exact ⟨w, d, hS, .inl e.1⟩
    · exact ⟨w, d, hS, .inr e.1⟩
  · cases h

theorem lookup_interpretation_skip {f : Id} {tps : List Ty} {js : List Interpretation} :
    ∀ {is : List Interpretation}, (∀ g us ps pts r b, Interpretation.Interpretation g us ps pts r b ∈ is →
      ¬ (f = g ∧ tps = us)) → lookup_interpretation (is ++ js) f tps = lookup_interpretation js f tps
  | [], _ => rfl
  | .Interpretation g us ps pts r b :: is, h => by
    rw [List.cons_append, lookup_interpretation, dite_eq_right fun e => h g us ps pts r b List.mem_cons_self e]
    exact lookup_interpretation_skip fun g us ps pts r b hm => h g us ps pts r b (List.mem_cons_of_mem _ hm)

/-- The encoded input interprets the uninterpreted functions with type parameters as `genInterps`
does, at the type arguments of `genKeep`: the interpretations that the checker adds are of other
functions, and those of the functions without type parameters are at none. -/
theorem lookup_allInterps_gen {C : Coverage} {R0 Re : InputRead} (hc : unintsAtCheck C R0 = true) {f : Id}
    {tps : List Ty} (hk : genKeep C R0 f tps = true) :
    lookup_interpretation (allInterps C R0 Re) f (encTys C.names tps) =
      lookup_interpretation (genInterps C R0) f (encTys C.names tps) := by
  obtain ⟨xs0, xs, -, hx, -, hxs, hl, -⟩ := genKeep_spec hk
  obtain ⟨e, he, rfl⟩ := unintTParams_mem hx
  have hck := List.all_eq_true.1 hc _ he
  simp only [Bool.and_eq_true, hx, unintGenCheck] at hck
  obtain ⟨-, ⟨⟨⟨-, hmg⟩, hdr⟩, -⟩, -⟩ := hck
  have hne : encTys C.names tps ≠ [] := by
    intro h0
    rw [encTys_map, List.map_eq_nil_iff] at h0
    subst h0
    exact hxs (List.length_eq_zero_iff.1 hl)
  rw [allInterps, guardedInterps, ← List.append_assoc, lookup_interpretation_skip]
  rintro g us ps pts r b hm ⟨rfl, rfl⟩
  rcases List.mem_append.1 hm with hm | hm
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨m, hm'⟩ := mergeInterps_names hm
      rw [hm'] at hmg
      simp at hmg
    · obtain ⟨w, d, hS, hwd⟩ := dropInterpsOf_names hm
      rw [hS] at hdr
      simp only [Option.all_some, Bool.and_eq_true, bne_iff_ne, ne_eq] at hdr
      rcases hwd with h | h
      · exact hdr.1 h.symm
      · exact hdr.2 h.symm
  · obtain ⟨u, -, hu⟩ := List.mem_filterMap.1 hm
    obtain ⟨_, _, _, _, _, _, hen, hei⟩ := guardedInterp_spec hu
    simp only [Interpretation.Interpretation.injEq] at hei
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hei
    obtain ⟨-, e0, -⟩ := encInterp_spec hen
    exact hne e0

/-- The types of elements of the coverage are those that `elemsAt` gives. -/
theorem teOf_of_TeOf (hel : elemsOk C.plain = true) {i : Nat} {T : Ty} (h : TeOf C.elems i T) : teOf C i T := by
  have hlt : i < top C := elems_lt (C := C.plain) hel i T h
  have hel' := hel
  simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel'
  have e : elemsAt C i = T := by
    rw [elemsAt_lt hlt]
    exact tyEq_eq (hel'.1.1 _ h).2
  exact ⟨by rw [← e, elemsAt_erase hel], fun _ => e.symm⟩

/-- What `Funs` assumes of the uninterpreted functions of the coverage, with the encoded
interpretations. -/
theorem unintsAt_of (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hi : Re.interps = allInterps C R0 Re)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hck : unintInterpsCheck C F R0 Re = true) (hit : InputRead.InterpsTyped O R0)
    (hL : C.sig.unint ≠ [] → O.LamsPure R0) (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true)
    (hgd : GenPastDecl C R0) : UnintsAt C R0.program Re.program (elemsAt C) := by
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hE := interpsEncodable_of hO h hfit hpl har hdc hUD hck hit hL hco
  have hck' := hck
  simp only [unintInterpsCheck, Bool.and_eq_true, List.all_eq_true (l := mergeInterps _ _)] at hck
  have hat := hck.1.1.1.1.2.1
  have hEG : InterpsEncodableG C R0 := interpsEncodableG_of hO h hfit hpl har hdc hUD hat
    (fun _ _ _ _ _ _ _ hk => by obtain ⟨_, _, -, -, hd, -⟩ := genInst_of_keep hat hck.1.1.1.1.2.2 hgd hk; exact hd)
    hit hL hco
  refine unints_sigOf' hfit.1 hat hE hEG (fun g ps pts r b' hm hg => ?_) (fun g tps hk => ?_)
  on_goal 2 =>
    show lookup_interpretation Re.interps g _ = _
    rw [hi]
    exact lookup_allInterps_gen hat hk
  obtain ⟨-, -, T, k', us, _, _, b, hT, hl, rfl, rfl, hb'⟩ := encInterp_spec hg
  refine ⟨guardedBody C R0 Re g ps (inBody R0 g) b', ⟨encTys C.names (erase_all (paramTysOf T)),
    encTy C.names (erase (resTyOf T)), ?_⟩, fun b0 ks k hb0 hks he => ?_⟩
  · show lookup_interpretation Re.interps g [] = _
    rw [hi, allInterps, lookup_interpretation_append]
    · exact lookup_interpretation_append_left
        (lookup_guardedInterps (by simp only [guardedInterp, hg, Option.map_some]) hm)
    · rintro g' us' ps' _ _ b' hm rfl
      rcases List.mem_append.1 hm with hm | hm
      · simpa using hck.1.2.1 _ hm
      · obtain ⟨T, e⟩ := dropInterpsOf_tps hm
        cases e
  rcases guardedBody_cases C R0 Re g ps (inBody R0 g) b' with e | ⟨T', y, B', p', ps0, y0, bb, hc, hT', hr', hs, e⟩
  · rw [e]; exact he
  obtain ⟨-, hfa, -, T1, T1', y1, B1, B1', p1, p1', ks1, k1, hT1, hT1', hr1, hr1', hpk, hA, -, hxs, -, -, -, hnb, -, -, hq0, hl0,
    hec, -⟩ := guardCheck_spec hc
  rw [hT] at hT1; cases hT1
  rw [hT'] at hT1'; cases hT1'
  rw [hr'] at hr1'; cases hr1'
  rw [arrow_erase hA] at hpk
  obtain ⟨hks1, hk1⟩ := pkind_fn hpk
  obtain ⟨hks2, hk2⟩ := hks T hT
  rw [hks1] at hks2; cases hks2
  rw [hk1] at hk2; cases hk2
  rw [resGuard_eq hT hr1] at hs
  obtain ⟨hsh, hq, hpl, hxl, hd0, hdx, hy0, hy0x⟩ := hs
  have hin : inBody R0 g = b := by simp only [inBody, hl]
  rw [hin] at hsh hb0
  subst hb0
  obtain ⟨u, hu, rfl⟩ := hm
  obtain ⟨ps1, _, _, b1, gt1, hl1, hids, hE1⟩ := hE u.1 u.2.1 u.2.2.1 u.2.2.2 hu T hT
  rw [hl] at hl1
  injection hl1 with hl1
  injection hl1 with e1 e2 e3 e4 e5 e6
  subst e3 e6
  subst hsh
  obtain ⟨-, -, hty, -, -⟩ := interpInsts_spec hE1
  have hlen : ps.length = (erase_all (paramTysOf T)).length :=
    ids_fit_exactly_length (ids_fit_erase hids)
  obtain ⟨b0', p0', hlb⟩ := encLamBody_guardWrap C.names (K_of C) R0.program (interpInsts C R0 T ps _) []
    hpl hxl (ctx_types_zip hq hlen) hd0 hdx hy0 hy0x (T := erase (resTyOf T)) hty (by
      rw [hr1]; simp only [erase]; exact hnb)
  subst hb'
  simp only [interpCtx] at e he ⊢
  rw [hlb] at e he ⊢
  rw [e, setGuard_guardWrap _ hxl]
  have hkl : ks.length = ps.length := by
    rw [← pkinds_kind C _ _ hks1, kindsOf_length, hlen]
  have hp := ((encodesCheck_sound hec).move (sigOf_extends fun _ _ _ _ hm => by rw [hfa] at hm; cases hm)).mono_te
    (fun i T h => teOf_of_TeOf hel h)
    (fun _ _ h => KTy.mono (fun _ _ h => ⟨teOf_of_TeOf hel h.1, h.2⟩) h) hq0 hl0
  exact encodes_guardSwap hpl hxl (map_lookup_zip hq hkl) hd0 hdx hy0 hy0x he (by rw [hxs]; exact hp)

/-- The results of a function value of its type are of the type of its result at all arguments, where the
results or the arguments are of types without refinements or invariants (`argTyOk`). -/
theorem resultsRefined_of (hO : O.Sound) (hTW : O.Answered) {R : InputRead} {T : Ty} {v : Value} (hT : isArrow T = true)
    (hv : FunTyped O R T v)
    (h : argTyOk R.ctors R.sorts (resTyOf T) = true ∨
      ∃ ts u, T = .FunctionType ts u ∧ ∀ t ∈ ts, argTyOk R.ctors R.sorts t = true) :
    ResultsRefined O R T v := by
  intro xs hxs n r hr
  cases T <;> try (cases hT; done)
  · obtain ⟨h1, h2⟩ := (hv.2.2 xs hxs).answer hTW n r hr
    rcases h with h | ⟨_, _, e, h⟩
    · exact has_type_arg hO hTW (ofTy_of_base _ h1) h
    · cases e
      exact h2 (have_types_arg hO hTW (args_ofTy hxs) h)
  · obtain ⟨h1, -⟩ := (hv.2.2 xs hxs).answer hTW n r hr
    rcases h with h | ⟨_, _, e, -⟩
    · exact fun bs _ => has_type_arg hO hTW (ofTy_of_base _ h1) h
    · cases e

/-- Closures apply alike under oracles that answer the questions about the program alike. -/
theorem apply_congr_at {O O' : Oracle} {Q : Program} (h : O.SameAt O' Q) (n : Int) (f : Value) (vs : List Value) :
    apply O' Q true n f vs = apply O Q true n f vs := by
  rw [apply.eq_def, apply.eq_def]
  simp only [eval_congr_at h]

/-- `resultsRefined_ref` from what the checks give: the input has no assumptions, the encoded types of the parameters
are of `argTyOk`, their tuple has values alike in both programs (`ArgAlike`) that the input keeps (`plainS`), and the
type of the results encodes to that of `T'` in the scope of the parameters of the dependent type (`CovEnc`). -/
theorem resultsRefined_ref_enc (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {Ls : List LambdaEntry} {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    {T T' : Ty} {k : Kind} (hA : isArrow T = true) (hA' : isArrow T' = true)
    (hee : erase T' = encTy C.names (erase T)) (htf : tidyFree (keptAt C.names (sigOf C)) T = true)
    {ks : List Kind} {k' : Kind} {Γ : List (Id × Kind)} (hkf : k = .fn ks k') (hasm : C.sig.asms = false)
    (hta : (erase_all (paramTysOf T')).all (argTyOk Re.ctors Re.sorts) = true)
    (hal : ArgAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      (.TupleType (erase_all (paramTysOf T))) (.tuple ks))
    (hadS : plainS (.TupleType (erase_all (paramTysOf T)))) (hΓ : resScope T T' ks = some Γ)
    (enc : CovPair (varOracle O C R0 Re Ls) C R0 Re Γ (resTyOf T) (resTyOf T') k')
    {ps : List Param} {b : Expr} {f' : Value}
    (hr : RelA (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (erase T) k (.ClosureV ps b (.Env [] [])) f')
    (hs : ResultsRefined O R0 T (.ClosureV ps b (.Env [] []))) :
    ResultsRefined (varOracle O C R0 Re Ls) Re T' f' := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hat : O.SameAt (varOracle O C R0 Re Ls) R0.program := encOracle_sameAt hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hsf : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have ht0 : (sigOf C).totalFns = true := by
    have h := hsc
    simp only [varSigCheck, Bool.and_eq_true] at h
    exact h.1.1
  subst hkf
  have heT : erase (.TupleType (erase_all (paramTysOf T))) = .TupleType (erase_all (paramTysOf T)) := by
    simp only [erase, erase_all_erase_all]
  have hty1 : ∀ env v t, (varOracle O C R0 Re Ls).has_type R0.program env v t = O.has_type R0.program env v t :=
    encOracle_has_type
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hap := fun m => apply_congr_at hat m (.ClosureV ps b (.Env [] []))
  rw [arrow_erase hA] at hr hee
  rw [arrow_erase hA', encTy] at hee
  simp only [Ty.FunctionType.injEq] at hee
  have harg : ∀ {T : Ty}, isArrow T = true → paramTys T = paramTysOf T := fun hT => by
    rename_i T; cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;> rfl
  intro xs' hxs m r' e
  rw [harg hA'] at hxs
  have tv : (varOracle O C R0 Re Ls).have_types Re.program (.Env [] []) xs'
      (encTys C.names (erase_all (paramTysOf T))) = true := by
    rw [← hee.1]
    refine have_types_arg hO1 hT1 ?_ (List.all_eq_true.1 hta)
    rw [erase_all_eq_map]
    exact List.forall₂_map_right_iff.2 (hxs.imp fun x t hx =>
      ofTy_of_tcv (P := Re.program) (T := erase t) (by rw [erase_erase]; exact hx.2))
  obtain ⟨xs, m', r, tx, hv, e1, hrr⟩ := result_back hB hR1 hk.keeps hSo hFn ht0 hasm (ftOf_same hsf) hr hal tv e
  rw [hap] at e1
  have hx0 : TCV O R0.program (.TupleType (erase_all (paramTysOf T))) (.TupleV xs) := by
    have h1 := hkS.keeps.typed _ heT hadS [] _ ((tupleV_iff hO1 hT1).2 tx)
    rw [hlS, ← hae] at h1
    have hd : DistinctEv O R0.program := distinctEv_of_respecting hO.toSoundRest hTW.respecting
    have hAd := admitted_of_checked (hTWF R0.program).checked
    have := tcad_of_admissible hO.toSoundRest (askChecked_of_admits hd hAd) (askEv_of_admits hd hAd (noOpaque_of_admits (hTWF R0.program)).ev) h1
    rwa [heT] at this
  obtain ⟨_, e2, hx1⟩ := tcv_tuple hx0
  cases e2
  have hxs0 : List.Forall₂ (ArgOf O R0) xs (paramTys T) := by
    rw [harg hA]
    refine argOfs_of_erase ?_
    have h1 := List.Forall₂.flip (tcvla_iff.1 hx1)
    rw [erase_all_eq_map] at h1 ⊢
    exact List.forall₂_map_right_iff.2 ((List.forall₂_map_right_iff.1 h1).imp fun x t hx =>
      ⟨ofTy_of_tcv (P := R0.program) (T := erase t) (by rw [erase_erase]; exact hx), by rw [erase_erase]; exact hx⟩)
  have hres := hs xs hxs0 m' r e1
  obtain ⟨ws, hw, hwe⟩ := relE_tuple hv
  have htu : tidyFree (keptAt C.names (sigOf C)) (resTyOf T) = true := by
    cases T <;> simp only [isArrow, Bool.false_eq_true] at hA <;> simpa only [tidyFree, resTyOf] using htf
  cases T <;> cases T' <;> simp only [resScope, reduceCtorEq, Option.some.injEq] at hΓ
  · subst hΓ
    exact enc.2 [] [] r r' (varsRel_nil _ _) hrr (.free htu) (by rw [hty1]; exact hres)
  · split at hΓ
    on_goal 2 => cases hΓ
    next hids =>
    cases hΓ
    intro bs' hb'
    rw [hids] at hb'
    obtain ⟨bs, hbs, hV⟩ := varsRel_bind (varsRel_nil [] []) hw hwe hb'
    simp only [List.append_nil] at hV
    exact enc.2 _ _ r r' hV hrr (.free htu) (by rw [hty1]; exact hres bs hbs)

/-- What the encoded program types without refinements relates to values that the input does: the results of the encoding
`f'` of a function `f` of the input are of the type of the result of `T'`, where those of `f` are of that of `T`
(`resultsRefined_ref_enc`). -/
theorem resultsRefined_ref (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    (hTe : typesBelow C C.elems = true) {T T' : Ty} {k : Kind} (hA : isArrow T = true) (hA' : isArrow T' = true)
    (hee : erase T' = encTy C.names (erase T)) (htf : tidyFree (keptAt C.names (sigOf C)) T = true) (hck : resultsRefCheck C F R0 Re T T' k = true)
    {ps : List Param} {b : Expr} {f' : Value}
    (hr : RelA (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (erase T) k (.ClosureV ps b (.Env [] [])) f')
    (hs : ResultsRefined O R0 T (.ClosureV ps b (.Env [] []))) :
    ResultsRefined (varOracle O C R0 Re Ls) Re T' f' := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  simp only [resultsRefCheck, Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨hasm, hta⟩, hck⟩ := hck
  split at hck
  on_goal 2 => cases hck
  next ks k =>
  simp only [Bool.and_eq_true] at hck
  obtain ⟨hft, hck⟩ := hck
  split at hck
  on_goal 2 => cases hck
  next Γ hΓ =>
  have hasE : erase_all (erase_all (paramTysOf T)) = erase_all (paramTysOf T) := erase_all_erase_all _
  have heT : erase (.TupleType (erase_all (paramTysOf T))) = .TupleType (erase_all (paramTysOf T)) := by
    simp only [erase, hasE]
  have hft' := hft
  simp only [argFnTyCheck, Bool.and_eq_true] at hft'
  have hal := (argFn_alike hO hTW hR hok h hi hc hU hne htot hsc hbl how hel hEx hk hY hTe hcov hft'.1 hft'.2 heT).2.1
  -- the types of the arguments that the input admits
  have hadS : plainS (.TupleType (erase_all (paramTysOf T))) := by
    obtain ⟨h1, -⟩ := argFnTyCheck_sound (ok := fun i => OwnedC (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
        OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
      (fun i hi => ⟨own_of_check hbl hB hfx how i hi,
        ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩)
      (fun i hm => And.intro (elems_of_check hO1 hT1 hok h hi hc hbl hel i hm)
        (elemsBack_of_check hO1 hT1 hok h hi hc hbl hel
          (fun d hd => hpl _ (hB.sortsS _ d.1 d.2 hd).1) i hm)) hft
    exact hkS.plain _ _ (h1.move (sigOf_extends hfa)) heT
  have enc := refTy_at hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hf hEx hpl hk hkS hY hD hW hTe hcov
    (I := encInsts C F (detInsts C R0.program Re.program) R0.program Re.program C.elems) rfl rfl
    (fun a s args args' k hm => encInsts_sound hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hf hEx hpl hk hkS hY hD hW
      hTe hcov (a, s, args, args', k) hm) (D := []) (m0 := none) (fun _ _ _ _ _ h => by cases h) hck none (fun h => by cases h)
    fun _ => rfl
  exact resultsRefined_ref_enc hO hTW hR hTWF hok h hi hc hU hne htot hsc hk hkS hA hA'
    hee htf rfl hasm hta hal hadS hΓ enc.covPair hr hs

/-- **An encoded interpretation without a guard is of the declared type of the encoded input**, from what the
encodings of the types say rather than from the checks that give it: the encoding of an interpretation of the input,
of the parameters `qs` and the body `c`, at the type `T1` of the input, whose closure is of `T1` and whose results
are refined, is of the type `T` that the encoded input declares, where `T1` encodes to `T` (`CovEnc`) and, where the
encoded input is total, the results of the closures that relate to those of `T1` whose results are refined are
refined (`hres`). -/
theorem encInterp_typed_enc (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi' : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) {Ls : List LambdaEntry}
    [KeepsAdmitted (varOracle O C R0 Re Ls) Re.program]
    (hco : ∀ g ts, (K_of C).callOk g ts = true)
    {T1 T : Ty} {qs : List Id} {c : Expr} (hA : isArrow T1 = true) (hA' : isArrow T = true)
    (hd : declared_type R0.sorts (erase T1) = true) (htf : tidyFree (keptAt C.names C.sig.sig) T1 = true)
    (enc : CovPair (varOracle O C R0 Re Ls) C R0 Re [] T1 T (Encoded.kindOf (K_of C) (erase T1)))
    (hres : Re.total = true → ∀ {ps : List Param} {b : Expr} {f' : Value},
      RelA (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (erase T1)
        (Encoded.kindOf (K_of C) (erase T1)) (.ClosureV ps b (.Env [] [])) f' →
      FunTyped (varOracle O C R0 Re Ls) Re T f' → ResultsRefined O R0 T1 (.ClosureV ps b (.Env [] [])) →
        ResultsRefined (varOracle O C R0 Re Ls) Re T f')
    (hq : erase_all (param_types (interpParams qs (erase_all (paramTysOf T1)))) = erase_all (paramTysOf T1))
    (hE : InterpEncodable C R0 T1 qs c (interpInsts C R0 T1 qs c))
    (hht : O.has_type R0.program (.Env [] []) (interpClosure T1 qs c) T1 = true)
    (hrs : R0.total = true → ResultsRefined O R0 T1 (interpClosure T1 qs c)) :
    let T' := T
    let v := interpClosure T' qs (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T1 qs c) []
      (interpCtx T1 qs) c)
    FunTyped (varOracle O C R0 Re Ls) Re T' v ∧
      (varOracle O C R0 Re Ls).has_type Re.program (.Env [] []) v T' = true ∧
      (Re.total = true → ResultsRefined (varOracle O C R0 Re Ls) Re T' v) := by
  intro T' v
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi' hc (Q := (sigOf C).quant)
  have hty1 : ∀ env v t, (varOracle O C R0 Re Ls).has_type R0.program env v t = O.has_type R0.program env v t :=
    encOracle_has_type
  obtain ⟨hgt, hp, hty, -, -⟩ := hE
  simp only [interpCtx] at hty
  have hplS := plainCheck_sort hpl
  have hee := enc.1
  have hcl : ∀ b, interpClosure T qs b = .ClosureV (interpParams qs (encTys C.names (erase_all (paramTysOf T1)))) b
      (.Env [] []) := fun b => by
    rw [interpClosure_arrow hA']
    rw [arrow_erase hA', arrow_erase hA, encTy, Ty.FunctionType.injEq] at hee
    rw [hee.1]
  simp only [T', v, interpCtx]
  rw [hcl]
  rw [interpClosure_arrow hA] at hht hrs
  obtain ⟨hr, ha, -, -⟩ := interp_rel hO1 hT1 hok h hi' hc hfit hpl har hdc hUD hco hIF hb
    hpf hef ((varOracle O C R0 Re Ls).lambdas Re.program) hgt (by rw [← arrow_erase hA]; exact hd)
    (erase_all_erase_all _) (erase_erase _) hq hp (by rw [param_ids_interpParams]; exact hty)
  rw [param_ids_interpParams, encParams_interpParams, ← arrow_erase hA] at hr ha
  have hht' := enc.2 [] [] _ _ (varsRel_nil _ _) ⟨hr.toE, ha⟩ (.free htf) (by rw [hty1]; exact hht)
  have hft := funTyped_of_has_type (T := T) hO1 hT1 hA' hht'
  refine ⟨hft, hht', fun ht => ?_⟩
  exact hres ht ⟨hr.toE, ha⟩ hft (hrs (htot.trans ht))

/-- **An encoded interpretation without a guard is of the declared type of the encoded input**: the encoding of an
interpretation of the input, of the parameters `qs` and the body `c`, at the type `T1` of the input, whose closure is
of `T1` and whose results are refined, is of the type `T` that the encoded input declares, where the encoding of `T1`
is of `T` (`interpTyCheck`) and its results are refined in the encoded input (`encInterp_typed_enc`). -/
theorem encInterp_typed (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi' : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    [KeepsAdmitted (varOracle O C R0 Re Ls) Re.program]
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (htb : typesBelow C C.elems = true)
    (hco : ∀ g ts, (K_of C).callOk g ts = true)
    {T1 T : Ty} {qs : List Id} {c : Expr} (hA : isArrow T1 = true) (hA' : isArrow T = true)
    (hd : declared_type R0.sorts (erase T1) = true) (htf : tidyFree (keptAt C.names C.sig.sig) T1 = true)
    (hrt : interpTyCheck C F R0 Re [] T1 T (Encoded.kindOf (K_of C) (erase T1)) = true)
    (har' : Re.total = true → argTyOk Re.ctors Re.sorts (resTyOf T) = true ∨
        (∃ ts u, T = .FunctionType ts u ∧ ∀ t ∈ ts, argTyOk Re.ctors Re.sorts t = true) ∨
        resultsRefCheck C F R0 Re T1 T (Encoded.kindOf (K_of C) (erase T1)) = true)
    (hq : erase_all (param_types (interpParams qs (erase_all (paramTysOf T1)))) = erase_all (paramTysOf T1))
    (hE : InterpEncodable C R0 T1 qs c (interpInsts C R0 T1 qs c))
    (hht : O.has_type R0.program (.Env [] []) (interpClosure T1 qs c) T1 = true)
    (hrs : R0.total = true → ResultsRefined O R0 T1 (interpClosure T1 qs c)) :
    let T' := T
    let v := interpClosure T' qs (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T1 qs c) []
      (interpCtx T1 qs) c)
    FunTyped (varOracle O C R0 Re Ls) Re T' v ∧
      (varOracle O C R0 Re Ls).has_type Re.program (.Env [] []) v T' = true ∧
      (Re.total = true → ResultsRefined (varOracle O C R0 Re Ls) Re T' v) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi' hc (Q := (sigOf C).quant)
  have hplS := plainCheck_sort hpl
  have enc := refTy_at hO hTW hR hTWF hok h hi' hc hU hne htot hsc hbl how hel hf hEx hplS hk hkS hY hD hW htb hcov
    (I := encInsts C F (detInsts C R0.program Re.program) R0.program Re.program C.elems) rfl rfl
    (fun a s args args' k hm => encInsts_sound hO hTW hR hTWF hok h hi' hc hU hne htot hsc hbl how hel hf hEx hplS hk hkS
      hY hD hW htb hcov (a, s, args, args', k) hm) (D := []) (m0 := none) (fun _ _ _ _ _ h => by cases h) hrt none
    (fun h => by cases h) fun _ => rfl
  have hee := enc.erased
  refine encInterp_typed_enc hO hTW hR hok h hi' hc hfit hpl har hdc hUD hIF hb hpf hef hne htot (Ls := Ls)
    hco hA hA' hd htf enc.covPair (fun ht _ _ _ hr hft hs => ?_) hq hE hht hrs
  rcases har' ht with h3 | h3 | h3
  · exact resultsRefined_of hO1 hT1 hA' hft (.inl h3)
  · exact resultsRefined_of hO1 hT1 hA' hft (.inr h3)
  · exact resultsRefined_ref hO hTW hR hTWF hok h hi' hc hU hne htot hsc hbl how hel hf hEx hplS hk hkS hY hD hW htb hA
      hA' hee htf h3 hr hs

/-- **What `GenPastRes` is to come from**: at each instance past `top C`, where the encoded input is total, what
`resultsRefCheck` gives below `top C` (`resultsRefined_ref_enc`): the input has no assumptions, the encoded types of
the parameters are of `argTyOk`, their tuple has values alike in both programs that the input keeps (`plainS`), and
the type of the results encodes in the scope of the parameters of the dependent type (`CovEnc` at `Γ`). -/
def GenPastResEnc (O1 : Oracle) (C : Coverage) (R0 Re : InputRead) (plainS : Ty → Prop) : Prop :=
  ∀ f xs T is, PastInst C R0 f xs T is → Re.total = true →
    ∃ ks k' Γ, Encoded.kindOf (K_of C) (erase (tyAt (xs.zip (is.map (elemsAt C))) T)) = .fn ks k' ∧
      C.sig.asms = false ∧
      (erase_all (paramTysOf (tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase T))))).all
        (argTyOk Re.ctors Re.sorts) = true ∧
      ArgAlike O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
        (.TupleType (erase_all (paramTysOf (tyAt (xs.zip (is.map (elemsAt C))) T)))) (.tuple ks) ∧
      plainS (.TupleType (erase_all (paramTysOf (tyAt (xs.zip (is.map (elemsAt C))) T)))) ∧
      resScope (tyAt (xs.zip (is.map (elemsAt C))) T)
        (tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase T))) ks = some Γ ∧
      CovPair O1 C R0 Re Γ (resTyOf (tyAt (xs.zip (is.map (elemsAt C))) T))
        (resTyOf (tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase T)))) k'

/-- **`GenPastRes` from the encodings of the instances past `top C`** (`GenPastEnc`, `GenPastResEnc`), where they
are tidy (`GenPastDecl`). -/
theorem genPastRes_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {Ls : List LambdaEntry} {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hat : unintsAtCheck C R0 = true) (hgd : GenPastDecl C R0) (hge : GenPastEnc (varOracle O C R0 Re Ls) C R0 Re)
    (hgr : GenPastResEnc (varOracle O C R0 Re Ls) C R0 Re plainS) : GenPastRes O (varOracle O C R0 Re Ls) C R0 Re := by
  intro f xs T is hp ht ps b f' hr hft hs
  obtain ⟨ks, k', Γ, hkf, hasm, hta, hal, hadS, hΓ, enc⟩ := hgr f xs T is hp ht
  obtain ⟨-, htf⟩ := hgd f xs T is hp
  have hA0 : isArrow T = true := by
    obtain ⟨e, he, hef⟩ := unintTParams_mem hp.1
    have hc := List.all_eq_true.1 hat _ he
    simp only [hef, Bool.and_eq_true, hp.1, unintGenCheck, hp.2.1] at hc
    obtain ⟨-, ⟨-, ⟨⟨⟨⟨⟨-, hA⟩, -⟩, -⟩, -⟩, -⟩⟩, -⟩ := hc
    exact hA
  exact resultsRefined_ref_enc hO hTW hR hTWF hok h hi hc hU hne htot hsc hk hkS (isArrow_tyAt hA0)
    (isArrow_tyAt (isArrow_encTy_erase hA0)) (hge f xs T is hp).1 htf hkf hasm hta hal hadS hΓ enc hr hs

/-- **The interpretations of the encoded input are of the types of its uninterpreted functions**, under
the oracle `varOracle`, where those of the input are and evaluation of the encoded program keeps the values
that the semantics admits (`KeepsAdmitted`).

The interpretations of uninterpreted functions with type parameters (`genInterps`) are typed at their
instances `tyAt (xs.zip tps) T` against the declaration of the encoded input at the encodings of `tps`
(`genDecl_of`), the way the others are, through `encInterp_typed`. The instance is checked by `genInstAt`:
below `top C` for each list of elements of the coverage, by `genBelowCheck` in `unintInterpsCheck`; past
`top C`, where `sigOf` has entries that no table of concrete types lists, it is the hypothesis `GenPast`. -/
theorem allInterps_typed (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Re.interps = allInterps C R0 Re) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    (hfc : fnsForwardCheck C = true) {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    [KeepsAdmitted (varOracle O C R0 Re Ls) Re.program]
    (hck : unintInterpsCheck C F R0 Re = true) (hit : InputRead.InterpsTyped O R0) (hL : C.sig.unint ≠ [] → O.LamsPure R0)
    (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true) (hG : GuardsOk C R0 Re)
    (hgd : GenPastDecl C R0) (hge : GenPastEnc (varOracle O C R0 Re Ls) C R0 Re)
    (hgr : GenPastRes O (varOracle O C R0 Re Ls) C R0 Re) :
    InputRead.InterpsTyped (varOracle O C R0 Re Ls) Re := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hU := unintsAt_of hO h hi hfit hpl har hdc hUD hck hit hL hco hgd
  have hi' := allInterps_merges hi
  have hcov := tysAt_cover hO1 hT1 hok h hi' hc (Q := (sigOf C).quant)
  have hty1 : ∀ env v t, (varOracle O C R0 Re Ls).has_type R0.program env v t = O.has_type R0.program env v t :=
    encOracle_has_type
  have hck' := hck
  simp only [unintInterpsCheck, Bool.and_eq_true, List.all_eq_true (l := Re.unintTys)] at hck'
  obtain ⟨⟨⟨⟨⟨⟨hcon, htb⟩, -⟩, -⟩, hun⟩, hne'⟩, hmt⟩ := hck'
  refine ⟨?_, fun f T hm => ?_, fun f tparams T hm tps ps pts r b hmi hl => ?_⟩
  · obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
    obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi' hc
    have r0 := Inox.Bridge.resolve_empty hO1
    exact contractsHold_of_keep (sigOf_extends hfa) hB (sigOk_sound hok.1)
      (funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU) (encOracle_respects hO hTW hR hne) hT1 hcov
      (fun b hb => by
        cases hb
        have hown := own_of_check hbl hB hfx how
        refine ⟨plain, ⟨hk.keeps, fun t k ha he => by
          have := hk.plainA C.elems [] [] hcov t k (.base ha fun h => by cases h) he
          rwa [r0] at this⟩, fun T T' k hr => ?_⟩
        simp only [resultBaseCheck, Bool.or_eq_true, Bool.and_eq_true] at hr
        rcases hr with hr | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        · exact bagBaseCheck_sound (sigOf_extends hfa) hown (elems_of_check hO1 hT1 hok h hi' hc hbl hel) T T' k hr
        · have he := tyEq_eq h1
          obtain ⟨-, hp, -⟩ := foPos_enc hO hTW hR (hTWF _) hok h hi' hc hU hne htot hsc hbl how hel hf hEx hk
            htb hcov hY hD r0 h3 he
          rw [r0] at hp
          exact .inr (.inr ⟨he, tyEq_eq h2, hp, h4⟩))
      (contractsHold_congr (encOracle_sameAt hO hTW hR hne) hty1 hit.1) hcon
  · have h1 := (hun _ hm).1
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq] at h1
    obtain ⟨⟨u, hu, rfl⟩, h1⟩ := h1
    obtain ⟨T1, hT, hA, -, hd, -⟩ := unintCallOk_spec h1
    obtain ⟨ps, _, _, b, hl, -⟩ := interp_of hO h hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hu)) hit
      (hL (List.ne_nil_of_mem hu)) hT hA hd
    obtain ⟨pts, r, b', he⟩ : ∃ pts r b', encInterp C R0 u.1 = some (.Interpretation u.1 [] ps pts r b') :=
      ⟨_, _, _, by simp only [encInterp, hl, hT]; rfl⟩
    exact ⟨ps, pts, r, guardedBody C R0 Re u.1 ps (inBody R0 u.1) b', by
      rw [hi]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨u, hu, by
        simp only [guardedInterp, he, Option.map_some]⟩))⟩
  · rw [hi] at hmi
    rcases List.mem_append.1 hmi with hmi | hmi
    on_goal 1 => rcases List.mem_append.1 hmi with hmi | hmi
    on_goal 2 => exact (dropUndeclared_spec hne'.2 hm hmi).elim
    · refine mergesTyped_of_check hO1 (fun K V hK hV => ?_) hmt hm hmi hl
      by_cases hx : exactFns C = []
      · exact fun _ _ _ _ _ _ => (varOracle_typingWF hO hTW hR hne hx (hTWF _)).admits _ _
          (.inr (.inr (by simp [noAsmV, noAsmFree, mergeBody, noAsm])))
      · have hw : mergeWideOf C R0 = mergeWide C R0 := by
          funext t; simp [mergeWideOf, List.isEmpty_iff, hx]
        rw [hw] at hK hV
        have hel : elemsOk C.plain = true := by
          simp only [coverCheck, Bool.and_eq_true] at h
          exact h.1.1.1.1.1.1.1.2
        exact mergeAdm_encoded hO hTW (hTWF _) (hTWF _) hok hel hfit.1 hfc (mergeFit_of hO hK) (mergeFit_of hO hV)
          (fun _ _ => merge_not_held (Q := Re.program) hK) (fun _ _ => merge_not_held (Q := Re.program) hV)
    · rw [guardedInterps] at hmi
      rcases List.mem_append.1 hmi with hmi | hmi
      swap
      · -- an interpretation of an uninterpreted function with type parameters, at an instance
        have hat : unintsAtCheck C R0 = true := by
          simp only [unintInterpsCheck, Bool.and_eq_true] at hck; exact hck.1.1.1.1.2.1
        have hgb : genBelowCheck C F R0 Re = true := by
          simp only [unintInterpsCheck, Bool.and_eq_true] at hck; exact hck.1.1.1.1.2.2
        obtain ⟨f', tps0, ps0, pts0, r0, b0, xs, T0, hm0, hkp, hT0, he⟩ := mem_genInterps_tys hmi
        simp only [Interpretation.Interpretation.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨xs', T0', hT0', -, hlen, -, -, hall, -⟩ := genDecl_of hck hkp
        rw [hT0, Option.some.injEq, Prod.mk.injEq] at hT0'
        obtain ⟨rfl, rfl⟩ := hT0'
        obtain ⟨rfl, rfl⟩ := hall _ _ hm
        obtain ⟨xs2, T2, hT2, -, hds, hgi⟩ := genInst_of_keep hat hgb hgd hkp
        rw [hT0, Option.some.injEq, Prod.mk.injEq] at hT2
        obtain ⟨rfl, rfl⟩ := hT2
        obtain ⟨-, ys, -, hys, -⟩ := genKeep_spec hkp
        obtain ⟨T4, hT4, -⟩ := unintTParams_tyAt hat hys
        rw [hT0, Option.some.injEq, Prod.mk.injEq] at hT4
        obtain ⟨rfl, rfl⟩ := hT4
        obtain ⟨e, he, -⟩ := unintTParams_mem hys
        have hne0 : C.sig.unint ≠ [] := List.ne_nil_of_mem he
        have hEG : InterpsEncodableG C R0 := interpsEncodableG_of hO h hfit hpl har hdc hUD hat
          (fun _ _ _ _ _ _ _ hk => by obtain ⟨_, _, -, -, hd, -⟩ := genInst_of_keep hat hgb hgd hk; exact hd)
          hit hL hco
        obtain ⟨-, -, gt, hEn⟩ := hEG _ _ _ _ _ _ _ _ hys hT0 hkp hm0
        have ht := hit.2.2 _ _ _ (unintTyAt_mem hT0) _ _ _ _ _ hm0 hlen
        rcases hgi with hgi | ⟨is, rfl, hpi, htf⟩
        · obtain ⟨hA, hA', hd, htf, hrt, har'⟩ := genInstOk_spec hgi
          have hcl0 := admissible_of_admitted ht.1.1
          rw [interpClosure_arrow hA] at hcl0
          obtain ⟨-, -, hq, -, -⟩ := QEquiv.closed_checks (P := R0.program) hO.toSoundRest (hL hne0) (arrow_erase hA) hcl0
          exact encInterp_typed hO hTW hR hTWF hok h hi' hc hfit hpl har hdc hUD hIF hb hpf hef hne htot hsc hbl how hel hf
            hEx hk hkS hY hD hW hU htb (hco hne0) hA hA' hd htf hrt har' hq (interpInsts_spec hEn) ht.2.1 ht.2.2
        · obtain ⟨_, _, hT5, -, -, -, hA5, -⟩ := genDecl_of hck hkp
          have hA0 : isArrow T0 = true := by rw [hT0] at hT5; cases hT5; exact hA5
          obtain ⟨e', he', hef'⟩ := unintTParams_mem hys
          have hd0 : declared_type R0.sorts (erase T0) = true := by
            have hc := List.all_eq_true.1 hat _ he'
            simp only [hef', Bool.and_eq_true, hys, unintGenCheck, hT0] at hc
            obtain ⟨-, ⟨-, ⟨⟨⟨⟨⟨-, -⟩, hd⟩, -⟩, -⟩, -⟩⟩, -⟩ := hc
            exact hd
          have hcl0 := admissible_of_admitted ht.1.1
          rw [interpClosure_arrow (isArrow_tyAt hA0)] at hcl0
          obtain ⟨-, -, hq, -, -⟩ := QEquiv.closed_checks (P := R0.program) hO.toSoundRest (hL hne0)
            (arrow_erase (isArrow_tyAt hA0)) hcl0
          exact encInterp_typed_enc hO hTW hR hok h hi' hc hfit hpl har hdc hUD hIF hb hpf hef hne htot (Ls := Ls)
            (hco hne0) (isArrow_tyAt hA0) (isArrow_tyAt (isArrow_encTy_erase hA0)) (declared_type_tyAt hA0 hd0 hds) htf
            (hge _ _ _ _ hpi) (fun ht' => hgr _ _ _ _ hpi ht') hq (interpInsts_spec hEn) ht.2.1 ht.2.2
      obtain ⟨u, hu, he⟩ := List.mem_filterMap.1 hmi
      obtain ⟨g, tps, ps', pts', r', b0, hen, hei⟩ := guardedInterp_spec he
      simp only [Interpretation.Interpretation.injEq] at hei
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hei
      obtain ⟨rfl, rfl, -⟩ := encInterp_spec hen
      cases List.length_eq_zero_iff.1 hl
      have h1 := (hun _ hm).1
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      obtain ⟨T1, hT, hA, hA', hd, htf, hrt, har'⟩ := unintCallOk_spec h1.2
      obtain ⟨qs, _, _, c, hl0, hq, ⟨hgt, hp, hty, -, -⟩, hht, hrs⟩ :=
        interp_of hO h hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hu)) hit (hL (List.ne_nil_of_mem hu)) hT hA hd
      simp only [encInterp, hl0, hT, Option.some.injEq, Interpretation.Interpretation.injEq, true_and] at hen
      obtain ⟨rfl, -, -, rfl⟩ := hen
      simp only [interpCtx] at hty ⊢
      have hplS := plainCheck_sort hpl
      have enc := refTy_at hO hTW hR hTWF hok h hi' hc hU hne htot hsc hbl how hel hf hEx hplS hk hkS hY hD hW htb hcov
        (I := encInsts C F (detInsts C R0.program Re.program) R0.program Re.program C.elems) rfl rfl
        (fun a s args args' k hm => encInsts_sound hO hTW hR hTWF hok h hi' hc hU hne htot hsc hbl how hel hf hEx hplS hk hkS
          hY hD hW htb hcov (a, s, args, args', k) hm) (D := []) (m0 := none) (fun _ _ _ _ _ h => by cases h) hrt none
        (fun h => by cases h) fun _ => rfl
      have hee := enc.erased
      have hcl : ∀ b, interpClosure T qs b = .ClosureV (interpParams qs (encTys C.names (erase_all (paramTysOf T1)))) b
          (.Env [] []) := fun b => by
        rw [interpClosure_arrow hA']
        rw [arrow_erase hA', arrow_erase hA, encTy, Ty.FunctionType.injEq] at hee
        rw [hee.1]
      simp only [List.zip_nil_right, Inox.Joined.tyAt_nil]
      rw [hcl]
      rw [interpClosure_arrow hA] at hht hrs
      have hin : inBody R0 u.1 = c := by simp only [inBody, hl0]
      rw [hin]
      by_cases hg : guardCheck C R0 Re u.1 = true
      swap
      · rw [guardedBody_of_not (by simpa using hg) qs c]
        obtain ⟨hr, ha, -, -⟩ := interp_rel hO1 hT1 hok h hi' hc hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hu)) hIF hb
          hpf hef ((varOracle O C R0 Re Ls).lambdas Re.program) hgt (by rw [← arrow_erase hA]; exact hd)
          (erase_all_erase_all _) (erase_erase _) hq hp (by rw [param_ids_interpParams]; exact hty)
        rw [param_ids_interpParams, encParams_interpParams, ← arrow_erase hA] at hr ha
        have hht' := RefEnc.pair enc rfl [] [] _ _ (varsRel_nil _ _) ⟨hr.toE, ha⟩ (.free htf) (by rw [hty1]; exact hht)
        have hft := funTyped_of_has_type (T := T) hO1 hT1 hA' hht'
        refine ⟨hft, hht', fun ht => ?_⟩
        rcases har' ht with h3 | h3 | h3 | h3
        · exact resultsRefined_of hO1 hT1 hA' hft (.inl h3)
        · exact resultsRefined_of hO1 hT1 hA' hft (.inr h3)
        · exact resultsRefined_ref hO hTW hR hTWF hok h hi' hc hU hne htot hsc hbl how hel hf hEx hplS hk hkS hY hD hW htb hA
            hA' hee htf h3 ⟨hr.toE, ha⟩ (hrs (htot.trans ht))
        · exact absurd h3 hg
      · obtain ⟨-, hfa, h1u, Tg, Tg', y, B, B', p, p', ks, k, hTg, hTg', hr0, hr', hpk, -, -, hxs, -, -, hB', hnb, -, hfv',
          hq0, hl0', hec, hdR, -, hgt'⟩ := guardCheck_spec hg
        rw [hT] at hTg; cases hTg
        have hT' := unintTyOf_of_one h1u hm
        rw [hT'] at hTg'; cases hTg'
        obtain ⟨ps0, y0, bb, hs⟩ := hG u.1 hg T y B' p' hT' hr' qs _ _ c hl0
        rw [guardedBody_of_shape hg hT' hr' hs]
        rw [resGuard_eq hT hr0] at hs
        obtain ⟨hsh, hqn, hpl0, hxl, hd0, hdx, hy0, hy0x⟩ := hs
        subst hsh
        have hqt := param_types_interpParams_eq _ _ hq (erase_all_erase_all _)
        have hlen : qs.length = (erase_all (paramTysOf T1)).length := by
          rw [← hqt, ← length_param_ids_types, param_ids_interpParams]
        obtain ⟨eb, ep, heb⟩ := encLamBody_guardWrap C.names (K_of C) R0.program (interpInsts C R0 T1 qs _) []
          hpl0 hxl (ctx_types_zip hqn hlen) hd0 hdx hy0 hy0x (T := erase (resTyOf T1)) hty (by
            rw [hr0]; simp only [erase]; exact hnb)
        rw [heb, setGuard_guardWrap _ hxl]
        rw [arrow_erase hA] at hpk
        have hk1 := pkind_kind C _ _ hpk
        have hel' : elemsOk C.plain = true := by
          simp only [coverCheck, Bool.and_eq_true] at h
          exact h.1.1.1.1.1.1.1.2
        have hpe := ((encodesCheck_sound hec).move (sigOf_extends fun _ _ _ _ hm => by rw [hfa] at hm; cases hm)).mono_te
          (fun i T h => teOf_of_TeOf hel' h)
          (fun _ _ h => KTy.mono (fun _ _ h => ⟨teOf_of_TeOf hel' h.1, h.2⟩) h) hq0 hl0'
        rw [← hxs] at hpe
        obtain ⟨hpp, -, hg0, hpt⟩ := guardTyped_spec hgt'
        rw [← hxs] at hpt
        have hfv : ∀ z, occurs_free z p' = true → z = y ∨ z ∈ refParams T := fun z hz => by
          rcases hfv' z (fvE_sound _ hz) with e | e
          · exact .inl e
          · exact .inr (hxs ▸ e)
        obtain ⟨hr, ha, -⟩ := interp_rel_guard hO1 hT1 hok h hi' hc hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hu)) hIF hb
          hpf hef ((varOracle O C R0 Re Ls).lambdas Re.program) hgt (by rw [← arrow_erase hA]; exact hd)
          (erase_all_erase_all _) (erase_erase _) hqt hp (by rw [param_ids_interpParams]; exact hty)
          (by rw [param_ids_interpParams]) (by rw [param_ids_interpParams]; exact heb) hk1
          (by rw [param_ids_interpParams]; exact hqn) (by rw [param_ids_interpParams]; exact hpl0)
          (by rw [param_ids_interpParams]; exact hxl) (by rw [param_ids_interpParams]; exact hd0)
          (by rw [param_ids_interpParams]; exact hdx) (by rw [param_ids_interpParams]; exact hy0) hy0x hpe hg0 hpt hfv hpp hdR
        rw [param_ids_interpParams, encParams_interpParams, ← arrow_erase hA] at hr ha
        have hht' := RefEnc.pair enc rfl [] [] _ _ (varsRel_nil _ _) ⟨hr.toE, ha⟩ (.free htf) (by rw [hty1]; exact hht)
        have hft := funTyped_of_has_type (T := T) hO1 hT1 hA' hht'
        refine ⟨hft, hht', fun _ => ?_⟩
        have hres : fnResultTy T = .RefinementType y B' p' := by
          rw [← hr']; cases T <;> rfl
        exact resultsRefined_guardWrap hO1 hT1 hA' hres (param_ids_interpParams _ _) hqn hpl0 hxl hd0 hdx hy0 hy0x hfv hB' hft

end

end Inox.BagInput
