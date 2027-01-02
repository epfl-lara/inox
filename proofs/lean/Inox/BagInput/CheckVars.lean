/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.UnintInterps
public import Inox.BagInput.VarSolution
public import Inox.BagInput.ArgSorts
public import Inox.Joined.ProgramLams
public import Inox.Joined.InterpLams
public import Inox.Joined.AdmissibleMonoL
public import Inox.BagInput.EncQuantAdmOf
public import Inox.BagInput.DropOnlyOf
public import Inox.BagInput.VarKeepsOf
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
# The check of inputs with bags whose variables are functions

`checkVars` computes the hypotheses of `solution_vars` and of the typing of the interpretations of the
encoded input, and `no_solution_of_checkVars` gives that the input has no solution where the encoded input
has none.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- Whether an expression has no lambdas that its evaluation may come to, to a depth. -/
def noLam : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .Lambda _ _ => false
  | n + 1, .Let _ a c => noLam n a && noLam n c
  | n + 1, e => (valKids e).all (noLam n)

/-- The evaluation of an expression of `noLam` comes to no lambdas. -/
theorem noLam_sound {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)}
    {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) : ∀ n, noLam n e = false := by
  induction h with
  | lam => intro n; cases n <;> rfl
  | @kid Γ Δ e a ps b ha _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have : (valKids e).all (noLam n) = false :=
        Bool.eq_false_iff.2 fun h => absurd (List.all_eq_true.1 h a ha) (by rw [ih n]; simp)
      cases e <;> first | exact this | simp [valKids] at ha
  | letV _ _ ih => intro n; cases n with | zero => rfl | succ n => simp only [noLam, ih n, Bool.and_false]
  | letA _ ih => intro n; cases n with | zero => rfl | succ n => simp only [noLam, ih n, Bool.false_and]

/-- The interpretations that the checker adds, of merges and of the functions that drop keys of multiplicity 0,
have pure bodies, without lambdas, at declared types. -/
theorem pure_addedInterps {N : Inox.Bags.Names} {S : CSig} {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty}
    {r : Ty} {body : Expr} (hm : Interpretation.Interpretation f us qs pts r body ∈ addedInterps N S Re)
    {ss : List ADTSort} (hd : declared_types ss us = true) {P : Program} :
    pure_expr ss body = true ∧ ¬ ∃ GT σ Γ Δ ps b, LamIn P GT σ Γ body Δ ps b := by
  have key : ∀ {body : Expr}, noLam 9 body = true → ¬ ∃ GT σ Γ Δ ps b, LamIn P GT σ Γ body Δ ps b :=
    fun h ⟨_, _, _, _, _, _, hl⟩ => by rw [noLam_sound hl 9] at h; cases h
  rcases List.mem_append.1 hm with hm | hm
  · unfold mergeInterps at hm
    split at hm
    · split at hm
      · obtain ⟨tps, -, he⟩ := List.mem_map.1 hm
        cases he
        exact ⟨by simp [pure_expr], key rfl⟩
      · cases hm
    · cases hm
  · unfold dropInterpsOf at hm
    split at hm
    · simp only [Inox.Bags.dropInterps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨T, -, e | e⟩ := hm <;>
        simp only [Inox.Bags.walkInterp, Inox.Bags.dropInterp, Interpretation.Interpretation.injEq] at e <;>
        obtain ⟨-, rfl, -, -, -, rfl⟩ := e
      · rename_i g _
        cases hk : Inox.Bags.innerOf N g (Inox.Bags.tyIn S.dropTys) T with
        | none => exact ⟨by simp [Inox.Bags.walkBody, Inox.Bags.keyOf, pure_expr, pure_exprs, hd], key rfl⟩
        | some p =>
          obtain ⟨d, A⟩ := p
          obtain ⟨-, rfl, -⟩ := Inox.Encoded.innerOf_some hk
          have hA : declared_types ss [A] = true := by
            simp only [declared_types, declared_type, Bool.and_eq_true, Bool.and_true] at hd ⊢
            exact hd.2
          exact ⟨by simp [Inox.Bags.walkBody, Inox.Bags.keyOf, pure_expr, pure_exprs, hd, hA], key rfl⟩
      · exact ⟨by simp [Inox.Bags.dropBody, pure_expr, pure_exprs, hd], key rfl⟩
    · cases hm

/-! ## The encoded interpretations declare the types of their lambdas -/


theorem param_ids_zip_len {ps : List Id} : ∀ {A B : List Ty}, A.length = B.length →
    param_ids (zip_params ps A) = param_ids (zip_params ps B) := by
  induction ps with
  | nil => intro A B _; simp [zip_params]
  | cons x ps ih =>
    intro A B h
    cases A <;> cases B <;> simp_all [zip_params, param_ids]
    exact ih h

/-- Parameters of erased types have no free variables in their types. -/
theorem fv_zip_erase (z : Id) : ∀ (ps : List Id) (ts : List Ty), occurs_free_params z (zip_params ps (erase_all ts)) = false
  | [], _ => by simp [zip_params, occurs_free_params]
  | _ :: _, [] => by simp [zip_params, erase_all, occurs_free_params]
  | x :: ps, t :: ts => by
    simp [zip_params, erase_all, occurs_free_params, fv_erase, fv_zip_erase z ps ts]

/-- **The lambda of an encoded body that isn't pure is closed** where that of the body of the input is: the
encoder keeps the free variables (`fv_enc`), and erased types have none. -/
theorem closed_encLamBody {N : Bags.Names} {K : EncCfg} {P : Program} {gt : List Inst} {ctx : List Param}
    (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false) {ps : List Id} {ts ts' : List Ty} {b : Expr}
    (hl : ts'.length = ts.length)
    (h0 : ctxVars [] (.Lambda (zip_params ps (erase_all ts)) b) = true) :
    ctxVars [] (.Lambda (zip_params ps (erase_all (encTys N (erase_all ts')))) (encLamBody N K P gt [] ctx b)) = true := by
  rw [ctxVars_nil_iff] at h0 ⊢
  intro z
  have h1 := h0 z
  have hl' : (erase_all (encTys N (erase_all ts'))).length = (erase_all ts).length := by
    simp only [erase_all_enc, encTys_length, length_erase_all, hl]
  simp only [occurs_free, fv_zip_erase, Bool.false_or, Bool.and_eq_false_iff, Bool.not_eq_false'] at h1 ⊢
  rw [fv_encLamBody N K P gt [] hK]
  rcases h1 with h1 | h1
  · left
    rw [param_ids_zip_len hl']; exact h1
  · right
    cases hz : occurs_free z (enc N K P gt [] ctx b)
    · rfl
    · rw [fv_enc hK b ctx z hz] at h1; cases h1

/-- The type of the parameters of an interpretation of the input, of an uninterpreted function without type
parameters, is that of the function, where `unintDeclCheck` holds. -/
theorem interp_pts_of (hid : InterpsDeclared R0) (hud : unintDeclCheck C R0 = true) {f : Id} {T : Ty}
    (hT : unintTyOf R0 f = some T) {ps : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hm : Interpretation.Interpretation f [] ps pts r b ∈ R0.interps) :
    erase_all pts = erase_all (paramTysOf T) := by
  obtain ⟨tparams, T', hm', hlen, hp, -⟩ := hid _ _ _ _ _ _ hm
  obtain rfl : tparams = [] := List.eq_nil_of_length_eq_zero hlen
  obtain ⟨-, -, hT', -⟩ := unintDeclCheck_spec hud hm'
  rw [hT] at hT'
  cases hT'
  simpa [tyAt_nil] using hp

/-- **The forms of the interpretations of the encoded input**: pure bodies, whose parameters are of declared types
where they come to lambdas, or, for the encodings of bodies of the input that aren't pure, bodies without lambdas,
of parameters of declared types, whose closures read only their parameters. -/
theorem allInterps_forms (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true) (hmc : mergeSigsCheck C Re = true)
    (hid : InterpsDeclared R0) (hW0 : InterpsWf R0.program)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true) :
    ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs Re.program →
      (pure_expr (pSs Re.program) body = true ∧
        ((∃ GT σ Γ Δ ps b, LamIn Re.program GT σ Γ body Δ ps b) → declared_types (pSs Re.program) (erase_all pts) = true)) ∨
      (anyE isLam noTy body = false ∧ declared_types (pSs Re.program) (erase_all pts) = true ∧
        ctxVars [] (.Lambda (zip_params qs (erase_all pts)) body) = true ∧
        ∃ us0 pts0 r0 b0, Interpretation.Interpretation f us0 qs pts0 r0 b0 ∈ R0.interps ∧
          pure_expr R0.sorts b0 = false) := by
  have hF := progFit_of hb hpf hef
  intro f us qs pts r body hm
  change _ ∈ Re.interps at hm
  rw [hi, allInterps] at hm
  rcases List.mem_append.1 hm with hm | hm
  · have hd : declared_types (pSs Re.program) us = true := by
      have := List.all_eq_true.1 (mergeSigs_all hmc) _ hm
      simp only [Bool.and_eq_true] at this
      exact this.1.1.2
    have h := pure_addedInterps hm hd (P := Re.program)
    exact .inl ⟨h.1, fun hl => absurd hl h.2⟩
  rcases List.mem_append.1 hm with hm | hm
  on_goal 2 => rw [genInterps_nil_of hud] at hm; cases hm
  obtain ⟨⟨f0, is, ks, k0⟩, hu, he⟩ := List.mem_filterMap.1 hm
  obtain ⟨_, _, _, _, _, b1, hen, hei⟩ := guardedInterp_spec he
  simp only [Interpretation.Interpretation.injEq] at hei
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hei
  obtain ⟨rfl, rfl, T, k, us0, pts0, r0, b, hT, hl, rfl, rfl, rfl⟩ := encInterp_spec hen
  obtain ⟨hA, hd, -⟩ := unintDeclCheckP_spec h (unintTyOf_mem hT)
  rw [arrow_erase hA] at hd
  obtain ⟨ps', pts', r', b', gt, hl', hids, hEn⟩ := hE _ is ks k0 hu _ hT
  rw [hl] at hl'
  cases hl'
  obtain ⟨hgt, hp, -, -, -⟩ := interpInsts_spec hEn
  have hgtd := instances_declared_gen hUD (declCheck_funs hdc) hgt
  have hds : declared_types R0.sorts (erase_all (paramTysOf T)) = true := by
    simp only [declared_type, Bool.and_eq_true] at hd; exact hd.1
  have hdp : declared_types (pSs Re.program) (erase_all (encTys C.names (erase_all (paramTysOf T)))) = true := by
    have := hF.declEnc _ hd
    simp only [encTy, declared_type, Bool.and_eq_true] at this
    rw [erase_all_enc, erase_all_erase_all]
    exact this.1
  have hin : inBody R0 f = b := by simp only [inBody, hl]
  obtain ⟨hmi, _, _, _, _, hie⟩ := lookup_interpretation_mem hl
  cases hie
  cases hpb : pure_expr R0.sorts b
  · -- a body that isn't pure: no guard, and an encoding without lambdas
    have hnl := hp.resolve_left (by rw [hpb]; simp)
    have hgc : guardCheck C R0 Re f = false := by
      cases hg : guardCheck C R0 Re f
      · rfl
      · have := hGP f hg
        rw [hin, hpb] at this
        cases this
    have hgb : guardedBody C R0 Re f qs (inBody R0 f) (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) []
        (interpCtx T qs) b) = encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) [] (interpCtx T qs) b := by
      rcases guardedBody_cases C R0 Re f qs (inBody R0 f) (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) []
          (interpCtx T qs) b) with e | ⟨-, -, -, -, -, -, -, hc, -⟩
      · exact e
      · rw [hgc] at hc; cases hc
    rw [hgb]
    refine .inr ⟨nl_encLamBody hnl, hdp, ?_, _, _, _, _, hmi, hpb⟩
    have hc0 := hW0.closed _ _ _ _ _ _ hmi hpb
    have hpts := interp_pts_of hid hud hT hmi
    refine closed_encLamBody (fun x t => fv_erase x t) (ts := pts0) ?_ hc0
    have := congrArg List.length hpts
    simp only [length_erase_all] at this
    exact this.symm
  · -- a pure body: as before
    refine .inl ⟨pure_guardedBody (pure_encLamBody hF.declEnc (fun t ht => declared_erase _ _ ht)
        (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
          (fun x u h => by simp [ctx_type] at h) hc he hT) (ctxDeclared_zip hds) hpb
        (pure_enc (sub := []) hF.declEnc (fun t ht => declared_erase _ _ ht)
          (fun x u h => by simp [ctx_type] at h)
          (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
            (fun x u h => by simp [ctx_type] at h) hc he hT) _ _
          (ctxDeclared_zip hds) hpb)), fun _ => hdp⟩

/-- **The interpretations of the encoded input declare the types of their lambdas** (`InterpsWf`): pure ones as
before, and the encodings of those of the input that aren't pure have no lambdas, so the oracle lists only their own
closures, which capture nothing and read only their parameters. -/
theorem interpsWf_allInterps (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true) (hmc : mergeSigsCheck C Re = true)
    (hid : InterpsDeclared R0) (hW0 : InterpsWf R0.program)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true) :
    InterpsWf Re.program := by
  have hF := allInterps_forms hi hb hpf hef hdc hUD hE h hud hmc hid hW0 hGP
  refine ⟨fun f us qs pts r body hm hp hl => ?_, fun S _ t ht => ?_, fun f us qs pts r body hm hp => ?_⟩
  · rcases hF _ _ _ _ _ _ hm with h | h
    · exact h.2 hl
    · obtain ⟨_, _, _, _, _, _, hl⟩ := hl
      rw [anyE_isLam_of_lamIn' hl] at h
      cases h.1
  · obtain ⟨⟨f, us, qs, pts, r, body⟩, hm, ht⟩ := List.mem_flatMap.1 ht
    dsimp only at ht
    split at ht
    · cases ht
    next hp =>
    rcases hF _ _ _ _ _ _ hm with h | ⟨hnl, -, -, -⟩
    · exact absurd h.1 hp
    obtain ⟨-, ht⟩ := mem_genLams.1 ht
    simp only [lamsAll, lamsOf] at ht
    rw [lamsOf_noLam _ hnl] at ht
    rcases List.mem_singleton.1 ht with rfl
    refine ⟨by simp [lamFrees, freeCtx, eCtx, declared_params], fun ⟨_, _, _, _, _, _, hl⟩ => ?_⟩
    rw [anyE_isLam_of_lamIn' hl] at hnl
    cases hnl
  · rcases hF _ _ _ _ _ _ hm with h | h
    · rw [h.1] at hp; cases hp
    · exact h.2.2.1

/-- **The encodings of the bodies of the input that aren't pure have no lambdas.** -/
theorem nonPureNoLam_allInterps (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true) (hmc : mergeSigsCheck C Re = true)
    (hid : InterpsDeclared R0) (hW0 : InterpsWf R0.program)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true) :
    NonPureNoLam Re.program := fun f us qs pts r body hm hp => by
  rcases allInterps_forms hi hb hpf hef hdc hUD hE h hud hmc hid hW0 hGP _ _ _ _ _ _ hm with h | h
  · rw [h.1] at hp; cases hp
  · exact h.1

/-- **The interpretations of the encoded input whose bodies aren't pure are those of interpretations of the input
whose bodies aren't pure.** -/
theorem nonPure_allInterps (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true) (hmc : mergeSigsCheck C Re = true)
    (hid : InterpsDeclared R0) (hW0 : InterpsWf R0.program)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hm : Interpretation.Interpretation f us qs pts r body ∈ pIs Re.program) (hp : pure_expr (pSs Re.program) body = false) :
    ∃ us0 pts0 r0 b0, Interpretation.Interpretation f us0 qs pts0 r0 b0 ∈ R0.interps ∧ pure_expr R0.sorts b0 = false := by
  rcases allInterps_forms hi hb hpf hef hdc hUD hE h hud hmc hid hW0 hGP _ _ _ _ _ _ hm with h | h
  · rw [h.1] at hp; cases hp
  · exact h.2.2.2

/-- The computed hypotheses of `no_solution_of_checkVars`, each with its name. -/
def varsChecks (L : BagLink) (C : Coverage) (es : List LamEntry)
    (G0 : List Inst) (LC : LamsCert) (R0 Re : InputRead) :
    List (String × Bool) :=
  [("the encoded input is the encoding of the input", coverCheck L C R0 Re),
    ("the elements of bags are those of the coverage", sigOfCheck C),
    ("the definitions fit the coverage", fitCheckQ C R0),
    ("the type parameters that the coverage lists as compared are compared by the bodies", baggedCheck C R0),
    ("no values of functions next to generic functions whose bags mention their type parameters",
      valsPlainCheck C),
    ("the kinds of the types of functions are those of the coverage", fnsForwardCheck C),
    ("the types of functions are of types of the input", fnKindsDeclaredCheck C R0),
    ("the input doesn't use the datatype of the encoder", plainCheck C.names R0),
    ("the sorts have the type parameters of the coverage", sortArityCheck C R0),
    ("the input declares its types", declCheck R0),
    ("the encoder's functions on bags are as defined",
      bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program),
    ("the encoder's equality of bags is as defined",
      eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs),
    ("the definitions of the encoded input are encodings",
      progFitCheck C.names L.inv L.bi R0.program Re.program),
    ("the uninterpreted functions of the input are of types of functions of the coverage",
      unintDeclCheck C R0),
    ("the instances of the functions of the encoded input are typed", instsFitCheck C R0 Re (LC.insts C R0) G0),
    ("the instances of the functions that the lambdas of the input call are typed",
      relInstsOk R0.program (inSigs C R0) LC.inst),
    ("the instances of the functions that the lambdas of the encoded input call are typed",
      relInstsOk Re.program (encSigs C R0 Re) LC.instE),
    ("the values of the elements of functions are typed", ownCheck C R0 Re ownFuel),
    ("the values of the elements of quantifiers are typed", elemsCheck C R0 Re ownFuel),
    ("the types of the functions that quantifiers range over are encoded", fnsWayCheck C R0 Re),
    ("the datatypes that hold functions and that functions take are encoded", argSortsCheck C R0.program Re.program),
    ("functions are total in both or neither", R0.total == Re.total),
    ("the programs differ", R0.ctors.length != Re.ctors.length),
    ("the interpretations of uninterpreted functions are typed", unintInterpsCheck C (dataSorts C R0.program Re.program) R0 Re),
    ("the lambdas of the input are pure where it has uninterpreted functions",
      C.sig.unint.isEmpty || LC.lams.all fun
        | .LambdaEntry _ b _ => pure_expr R0.sorts b),
    ("the functions of the signature are total", varSigCheck C R0.program),
    ("the functions of the variables have encodings", varsEncCheck C R0.program Re.program),
    ("the invariants and predicates of datatypes that hold functions have encodings", varSortsCheck C R0.program Re.program),
    ("the lambdas of the input have encodings",
      lamsEncCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
        LC.entries LC.certs),
    ("the lambdas of the input with type parameters have encodings",
      lamsPolyCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
        LC.entries LC.poly),
    ("the bodies of the lambdas with type parameters keep their types under substitutions",
      lamsSubstCheck C R0 Re LC),
    ("the lambdas of the encoded input are encodings, where these are the functions that quantifiers range over",
      exactLamsCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
        LC.allCerts es)]

/-- An oracle that admits the closures of two lists of lambdas admits those of both. -/
theorem admitsLams_append {O : Oracle} {P : Program}
    {lams lams' : List (List Param × Expr × List Param)} (h : O.AdmitsLams P lams) (h' : O.AdmitsLams P lams') :
    O.AdmitsLams P (lams ++ lams') :=
  fun ps b ctx hm => (List.mem_append.1 hm).elim (h ps b ctx) (h' ps b ctx)

/-- Whether the constant lambdas of the quantifier steps of the encoded input are encodings, as `exactLamsCheck` says,
of those of the input (`constCerts`), so that the oracle of the encoding admits their closures (`Inox.Joined.truthCheckX`). -/
def constsCheck (C : Coverage) (R0 Re : InputRead) (LC : LamsCert) : Bool :=
  exactLamsCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
    (constCerts C R0 Re LC) Re.constEntries

/-- Whether the hypotheses of `no_solution_of_checkVars` that are computed hold. -/
def checkVars (L : BagLink) (C : Coverage) (es : List LamEntry)
    (G0 : List Inst) (LC : LamsCert) (R0 Re : InputRead) : Bool :=
  (varsChecks L C es G0 LC R0 Re).all (·.2)

/-- Where `unintDeclCheck` holds, the input declares no uninterpreted functions with type parameters. -/
theorem hasGenUnints_of_unintDeclCheck (h : unintDeclCheck C R0 = true) : hasGenUnints R0 = false := by
  simp only [hasGenUnints, List.any_eq_false, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not]
  intro p hp
  obtain ⟨f, xs, T⟩ := p
  exact (unintDeclCheck_spec h hp).1

/-- **What `checkVars` says of the programs of the input and of the encoded input**, for typed interpretations of
the input, of the types of its uninterpreted functions: they differ, those of the encoded input declare the types of
their lambdas (`InterpsWf`) and the bodies of their interpretations that aren't pure have none,
and the instances of functions that `relInstsOk` accepts in either hold, next to those of its uninterpreted
functions (`inSigs`, `encSigs`). -/
theorem programs_of_checkVars (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    {es : List LamEntry} {G0 : List Inst} {LC : LamsCert} (h : checkVars L C es G0 LC R0 Re = true)
    (hid : InterpsDeclared R0) (hit : InputRead.InterpsTyped O R0) (hQ : InterpsQuantOk C R0)
    (hQS : InterpsQSkel R0) (hW0 : InterpsWf R0.program)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true) :
    R0.program ≠ Re.program ∧ (InterpsWf Re.program ∧ NonPureNoLam Re.program ∧
      ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs Re.program →
        pure_expr (pSs Re.program) body = false →
          ∃ us0 pts0 r0 b0, Interpretation.Interpretation f us0 qs pts0 r0 b0 ∈ R0.interps ∧
            pure_expr R0.sorts b0 = false) ∧ unintDeclCheck C R0 = true ∧
      (∀ G, relInstsOk R0.program (inSigs C R0) G = true → InstsHold R0.program (G ++ sigInsts (inSigs C R0))) ∧
      ∀ G, relInstsOk Re.program (encSigs C R0 Re) G = true →
        InstsHold Re.program (G ++ sigInsts (encSigs C R0 Re)) := by
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h, hc, hfit, hbg, hvl, hfc, hfd, hpl, har, hdc, hb, hef, hpf, hud, hif, hli, hle, how, hel, hfw, has, htot, hlen, hm, -, -⟩ := h
  have hne : R0.program ≠ Re.program := fun e => hlen (by
    simp only [InputRead.program, Program.Program.injEq] at e
    rw [e.2.1])
  have hat : unintsAtCheck C R0 = true := by
    have h := hm
    simp only [unintInterpsCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.2.1
  have hUD : UnintDeclGen C R0 := (unintDecl_of hat hud hid).gen
  have hudP : unintDeclCheckP C R0 = true := unintDeclCheckP_of hud
  have hng : hasGenUnints R0 = false := hasGenUnints_of_unintDeclCheck hud
  have hEG0 : InterpsEncodableG C R0 := fun f _ _ _ _ _ _ _ hx hT => by
    exact absurd (unintDeclCheck_spec hud (unintTyAt_mem hT)).1 (unintTParams_ne_nil hx)
  have hfa : FitAll C R0 ∧ fitBase C R0 = true := ⟨fitAll_polyQ (by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2) hfit hUD (baggedOk_of_Q hfit hbg) har, fitBase_of_Q hfit⟩
  have hEn := interpsEncodable_of hO h hfa hpl har hdc hUD hm hit hQ fun hne =>
    callOk_of_vals hvl (.inr hne)
  have hIF := instsFit_of hO.toSoundRest hi hb hpf hef hdc hUD hEn hudP hat hEG0 hid (plainCheck_sort hpl) (by simp only [coverCheck, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2) hQS
    (within_of_rel (interped_in hud hid hEn) hli) hif
  have hmc : mergeSigsCheck C Re = true := by
    have h := hif
    simp only [instsFitCheck, Bool.and_eq_true] at h
    exact h.1.2
  exact ⟨hne, ⟨interpsWf_allInterps hi hb hpf hef hdc hUD hEn hudP hud hmc hid hW0 hGP,
    nonPureNoLam_allInterps hi hb hpf hef hdc hUD hEn hudP hud hmc hid hW0 hGP,
    fun _ _ _ _ _ _ hm hp => nonPure_allInterps hi hb hpf hef hdc hUD hEn hudP hud hmc hid hW0 hGP hm hp⟩, hud,
    fun _ => instsHold_of_rel (interped_in hud hid hEn),
    fun _ => instsHold_of_rel (interped_out hO.toSoundRest hi hb hpf hef hdc hUD hEn hudP hmc hIF hQS)⟩

/-- The types of functions of `exactFns` are as `exactFnsCheck` says where `checkVars` accepts the coverage. -/
theorem exactFnsCheck_of_checkVars {es : List LamEntry} {G0 : List Inst} {LC : LamsCert}
    (h : checkVars L C es G0 LC R0 Re = true) (hx : exactFns C ≠ []) : exactFnsCheck C = true := by
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  have hxl := h
  repeat (obtain ⟨-, h⟩ := h; have hxl := h)
  simp only [exactLamsCheck, Bool.or_eq_true, List.isEmpty_iff, hx, false_or, Bool.and_eq_true] at hxl
  exact hxl.1.1

/-- **`checkVars` decides that the input, whose variables may be functions, has no solution where the
encoded input has none** under the oracles that admit every function or, where quantifiers range over functions or
functions take functions (`exactFns`), under those that admit the lambdas `es` of the encoded input, and in
both cases under those of `ResAdm`. What is left is about evaluation and
the oracle, not about the certificate: the lambdas that the oracle lists for the input are those of
the certificate (`O.LamsIn`), the interpretations of the input are typed (`InterpsTyped`), of the types of its
uninterpreted functions (`InterpsDeclared`), evaluation keeps closures admissible in the encoded
program (`VarKeeps`, `KeepsAdmitted`) and in the input (`InKeeps`), and, where quantifiers
range over functions or functions take functions, the input admits its lambdas (`hin`). -/
theorem no_solution_of_checkVars (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hTW : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hi : Re.interps = allInterps C R0 Re)
    {es : List LamEntry} {G0 : List Inst} {LC : LamsCert}
    (h : checkVars L C es G0 LC R0 Re = true)
    (hid : InterpsDeclared R0)
    {Li : List LambdaEntry}
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas R0.program) = true →
      LambdaEntry.LambdaEntry ps b ctx ∈ LC.lams ∨ LambdaEntry.LambdaEntry ps b ctx ∈ Li)
    (hLi : ∀ gt, instances_ok R0.program gt gt = true → ∀ ps b tys, declared_params R0.sorts (env_subst O tys) = true →
      LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.program gt Li
        (QLDS O R0.program Re.program (LC.entries ++ nonPureEntries Re.program) R0.sorts C.names (sigOf C)) ps b tys)
    (hit : InputRead.InterpsTyped O R0) (hQ : InterpsQuantOk C R0) (hGd : GuardsOk C R0 Re)
    (hQS : InterpsQSkel R0)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)) C R0 Re plain)
    (hkS : InKeeps (varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)) C R0 Re plainS)
    [KeepsAdmitted (varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)) Re.program]
    (hin : exactFns C ≠ [] → O.AdmitsTyped R0.program (LC.allCerts.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx)))
    (hcc : constsCheck C R0 Re LC = true)
    (hinC : exactFns C ≠ [] → O.AdmitsTyped R0.program
      ((constCerts C R0 Re LC).map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx)))
    (hno : ∀ O1 : Oracle, O1.Sound → O1.Answered → (∀ Q, (exactFns C ≠ [] → progPartial Re.program = false) → O1.TypingWF Q) →
      (exactFns C = [] → ∀ Q, O1.NoOpaque Q) →
      (exactFns C ≠ [] → O1.AdmitsLams Re.program (es ++ Re.constEntries) ∧
        CarriesLams O O1 C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re
        (LC.insts C R0) (LC.instsE C R0 Re) LC.allCerts es) → ResAdm O1 Re.program → O1.Respects → O1.ExtCoherent →
      KeepsAdmitted O1 Re.program →
      InputRead.InterpsTyped O1 (refinedIn C R0 Re) → ∀ vs, ¬ InputSolution O1 Re vs) :
    ∀ vs, ¬ InputSolution O R0 vs := by
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h, hc, hfit, hbg, hvl, hfc, hfd, hpl, har, hdc, hb, hef, hpf, hud, hif, hli, hle, how, hel, hfw, has, htot, hlen, hm, -, hsc,
    hvc, hvs, hls, hlq, hlt, hxl⟩ := h
  have hne : R0.program ≠ Re.program := fun e => hlen (by
    simp only [InputRead.program, Program.Program.injEq] at e
    rw [e.2.1])
  have hi' := allInterps_merges hi
  have hat : unintsAtCheck C R0 = true := by
    have h := hm
    simp only [unintInterpsCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.2.1
  have hUD : UnintDeclGen C R0 := (unintDecl_of hat hud hid).gen
  have hudP : unintDeclCheckP C R0 = true := unintDeclCheckP_of hud
  have hng : hasGenUnints R0 = false := hasGenUnints_of_unintDeclCheck hud
  have hEG0 : InterpsEncodableG C R0 := fun f _ _ _ _ _ _ _ hx hT => by
    exact absurd (unintDeclCheck_spec hud (unintTyAt_mem hT)).1 (unintTParams_ne_nil hx)
  have hfa : FitAll C R0 ∧ fitBase C R0 = true := ⟨fitAll_polyQ (by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2) hfit hUD (baggedOk_of_Q hfit hbg) har, fitBase_of_Q hfit⟩
  have hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true := fun hne =>
    callOk_of_vals hvl (.inr hne)
  have hEn := interpsEncodable_of hO h hfa hpl har hdc hUD hm hit hQ hco
  have hIF := instsFit_of hO.toSoundRest hi hb hpf hef hdc hUD hEn hudP hat hEG0 hid (plainCheck_sort hpl) (by simp only [coverCheck, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2) hQS
    (within_of_rel (interped_in hud hid hEn) hli) hif
  have hmc : mergeSigsCheck C Re = true := by
    have h := hif
    simp only [instsFitCheck, Bool.and_eq_true] at h
    exact h.1.2
  have hAdm : EncQuantAdm (varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)) C R0 Re
      ((varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)).lambdas Re.program) := by
    rw [show (varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)).lambdas Re.program =
      LC.entries ++ nonPureEntries Re.program from encOracle_lambdas]
    exact encQuantAdm_of hO hi hb hpf hef hdc hUD hudP hIF hQS hit hGP _ _
  have hGi := instsHold_of_rel (interped_in hud hid hEn) hli
  have hGe := instsHold_of_rel (interped_out hO.toSoundRest hi hb hpf hef hdc hUD hEn hudP hmc hIF hQS) hle
  have hLS : LC.Subst C R0 Re := LC.subst_of_check hb hpf hef
    (within_of_rel (interped_in hud hid hEn) hli)
    (within_of_rel (interped_out hO.toSoundRest hi hb hpf hef hdc hUD hEn hudP hmc hIF hQS) hle) hli hle hlq hlt
  have hf : FnsForward O C R0 Re (LC.entries ++ nonPureEntries Re.program) := fnsForward_of_checksP hO hTA hR hok
    h hi' hc hfc hfd hfit (baggedOk_of_Q hfit hbg) hvl hpl har hdc hUD hIF (dropOnly_of_all hi (dropCheck_of_cover h))
    rfl (fun _ _ _ => rfl) hb hpf hef
    fun _ hgt => lamsEnc_of_checks hO hTA hR hok h hi' hc (plainCheck_sort hpl) hb hpf hef hGi hGe hls hlq hLS hL har
      (fitBase_cmp hfa.2) hgt (fun _ _ _ hm => mem_lambda_iff.2 (List.mem_append_left _ (mem_lambda_iff.1 hm)))
      (hLi _ hgt)
  have hW1 : exactFns C = [] → ∀ Q, (varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)).NoOpaque Q := fun hx Q =>
    (varOracle_typingWF hO hTA hR hne hng hx (hTW Q)).noOpaque
  have h1 : (varOracle O C R0 Re (LC.entries ++ nonPureEntries Re.program)).Sound := encOracle_sound hO hTA hR hne
  have hU := unintsAt_of hO h hi hfa hpl har hdc hUD hm hit hQ hco fun _ _ _ _ hp => (not_pastInst hud hp).elim
  have hG : exactFns C ≠ [] → exactFnsCheck C = true := fun hx => by
    simp only [exactLamsCheck, Bool.or_eq_true, List.isEmpty_iff, hx, false_or, Bool.and_eq_true] at hxl
    exact hxl.1.1
  have hY := argSorts_of hO hTA hR hTW hok hng h hi' hc hU hne htot hsc (sigOfCheck_sound hc).1 how hel
    (plainCheck_sort hpl) hf hk hkS hG has
  have hEx := exactAdmits_of hO hTA hR hTW hok hng h hi' hc hU hne htot hsc (sigOfCheck_sound hc).1 how hel
    (plainCheck_sort hpl) hf hk hkS hG hY
  have hW := oneWay_of hO hTA hR hTW hok hng h hi' hc hU hne htot hfw hsc (sigOfCheck_sound hc).1 how hel
    (plainCheck_sort hpl) hf hEx hY hk hkS
  intro vs hs
  have hs' : Solves O R0 vs := by
    obtain ⟨hty, hq⟩ := hs
    exact ⟨hty.imp fun _ _ h => h.elim (·.2.1) (·.1), hq⟩
  obtain ⟨vs', hs1⟩ := solution_vars hO hTA hR hTW hok hng h hi' hc hU hne htot
    hsc hvc hvs (sigOfCheck_sound hc).1 how hel hf hEx (plainCheck_sort hpl) hk hkS hY hW hs'
  exact hno _ h1 (encOracle_answered hO hTA hR hne)
    (fun Q hT => varOracle_typing hO hTA hR hne hng hG hT hTW Q) hW1
    (fun hx =>
      have hl := varOracle_lams hO hTA hR hTW hok hng h hi' hc hU hne htot hsc (sigOfCheck_sound hc).1 how hel
        (plainCheck_sort hpl) hf hEx hY hk hkS hGi hGe hx hxl (hin hx)
      ⟨admitsLams_append hl.1
        (varOracle_lams hO hTA hR hTW hok hng h hi' hc hU hne htot hsc (sigOfCheck_sound hc).1 how hel
          (plainCheck_sort hpl) hf hEx hY hk hkS hGi hGe hx hcc (hinC hx)).1, hl.2⟩)
    (varOracle_resAdm hO hTA hR hTW hok hng h hi' hc hU hne htot hsc (sigOfCheck_sound hc).1 how hel
      (plainCheck_sort hpl) hf hEx hY hk hG)
    (encOracle_respects hO hTA hR hne) (encOracle_extCoherent hO hR hne hE)
    ‹_›
    (allInterps_typed hO hTA hR hTW hok hng h hi hc hfa hpl har hdc hUD hIF hb hpf hef hne htot hsc hfc
      (sigOfCheck_sound hc).1 how hel hf hEx hk hkS hY
      (dataSorts_sound hO hTA hR (hTW _) hok hng h hi' hc hU hne htot hsc hvs (sigOfCheck_sound hc).1
        how hel hf hEx hk hY hW) hW hm hit hQ hco hGd (fun _ _ _ _ hp => (not_pastInst hud hp).elim)
        (fun _ _ _ _ hp => (not_pastInst hud hp).elim) (fun _ _ _ _ hp => (not_pastInst hud hp).elim) hAdm hGP) vs' hs1

end

end Inox.BagInput
