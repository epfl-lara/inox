/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Admitting
public import Inox.TypeParams
public import Inox.BagInput.FnsForwardOf
public import Inox.BagInput.LamCheckC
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
# The encodings of the closures of the lambdas of the input, from a certificate

`lamsEnc_of_check`: the closures of the lambdas that the oracle admits in the input have the
encodings that `LamsEnc` asks, at every type bindings, where a certificate lists each of these
lambdas (`O.LamsIn`) and `lamsEncCheck` accepts it. The lambdas are without type parameters
(`entryClosed`), so that the type bindings of a closure don't matter to its types
(`type_of_noTP`), and one entry of the certificate serves for all of them. The types of the
elements that the encodings use are those without type parameters.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## The type bindings of closures -/

/-- Sound oracles resolve types alike. -/
theorem resolve_eq {O O' : Oracle} (hO : O.Sound) (hO' : O'.Sound) : O.resolve = O'.resolve :=
  (congrArg Oracle.resolve hO.eq_base_admits).trans (congrArg Oracle.resolve hO'.eq_base_admits).symm

theorem ctx_type_env_subst {O : Oracle} : ∀ {tys : List TypeBinding} {x y : Id} {u : Ty} {uenv : List TypeBinding},
    lookup_type tys x = some (.TypeBinding y u uenv) → ctx_type (env_subst O tys) x = some (O.resolve uenv u)
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: tys, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    simp only [env_subst, ctx_type]
    split at h
    · rename_i hxz; cases h; simp [hxz]
    · rename_i hxz; simp only [hxz, ↓reduceDIte]; exact ctx_type_env_subst h

/-- Type bindings to declared types are related to their encodings. -/
theorem tysRel_of_declared {O : Oracle} (hO : O.Sound) {N : Names} {ss : List ADTSort}
    (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) {tys : List TypeBinding}
    (hd : declared_params ss (env_subst O tys) = true) : TysRel N tys (encTBs N tys) := by
  refine ⟨rfl, fun O' hO' x => ?_⟩
  rw [hO'.resolve]
  cases hl : lookup_type tys x with
  | none => simp only [hl]; rfl
  | some b =>
    obtain ⟨y, u, uenv⟩ := b
    simp only [hl]
    rw [resolve_eq hO' hO]
    exact declared_noBag hW _ (declared_ctx_type hd (ctx_type_env_subst hl))

/-! ## Entries without type parameters -/

/-- Whether a lambda of the parameters `ps` and the body `b`, in the context `ctx`, has no type
parameters. -/
def entryClosed (ps : List Param) (b : Expr) (ctx : List Param) : Bool :=
  noTPPs ps && noTPE b && noTPPs ctx

theorem noTPPs_types : ∀ {ps : List Param}, noTPPs ps = true → noTPs (param_types ps) = true
  | [], _ => rfl
  | .Param _ _ :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [param_types, noTPs, Bool.and_eq_true]
    exact ⟨h.1, noTPPs_types h.2⟩

section
variable (s1 s2 : List Param) {ps ctx : List Param} {b : Expr} (h : entryClosed ps b ctx = true)
include h

theorem substTypes_closed : subst_types s1 (param_types ps) = subst_types s2 (param_types ps) := by
  simp only [entryClosed, Bool.and_eq_true] at h
  exact subst_types_noTP s1 s2 _ (noTPPs_types h.1.1)

theorem entryCtxS_closed : entryCtxS s1 ctx = entryCtxS s2 ctx := by
  simp only [entryClosed, Bool.and_eq_true] at h
  simp only [entryCtxS, subst_params_noTP s1 s2 ctx h.2]

theorem lamBody_closed {P : Program} {gt : List Inst} :
    type_of P gt s1 (lamBodyCtx s1 ps ctx) b = type_of P gt s2 (lamBodyCtx s2 ps ctx) b := by
  have hb : noTPE b = true := by simp only [entryClosed, Bool.and_eq_true] at h; exact h.1.2
  simp only [lamBodyCtx, substTypes_closed s1 s2 h, entryCtxS_closed s1 s2 h]
  exact type_of_noTP s1 s2 hb

end

/-- An entry of a certificate at another substitution. -/
def withSub (s : List Param) (p : LambdaEntry × LamCert) : LambdaEntry × LamCert := (p.1, { p.2 with sub := s })

/-- Whether the entries of a certificate, and what they are encoded to, have no type parameters. -/
def certClosed (N : Names) (Cc : List (LambdaEntry × LamCert)) : Bool :=
  Cc.all fun p => match p.1 with
    | .LambdaEntry ps b ctx => entryClosed ps b ctx && entryClosed p.2.ps' p.2.body' (encParams N ctx)

/-- `lamsCheck` of entries without type parameters holds at any substitution and under any
instances, where the bodies type check under some. -/
theorem lamsCheck_withSub {N : Names} {S : CSig} {Te : Types} {g : List (Id × Kind) → Expr → Kind}
    {K : EncCfg} {P Pe : Program} {Gi Ge : List Inst} {Le : List LambdaEntry}
    {Cc : List (LambdaEntry × LamCert)} (hcl : certClosed N Cc = true)
    (h : lamsCheck N S Te g K P Gi Le Cc = true) (hGi : InstsHold P Gi)
    (ht : lamTypedCheck N P Gi Pe Ge Cc = true)
    (s : List Param) {gt : List Inst} (hgt : instances_ok P gt gt = true) :
    lamsCheck N S Te g K P gt Le (Cc.map (withSub s)) = true := by
  simp only [lamTypedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  simp only [certClosed, lamsCheck, List.all_eq_true, List.forall_mem_map] at hcl h ⊢
  rintro ⟨⟨ps, b, ctx⟩, c⟩ hp
  have h1 := h _ hp
  have h2 := hcl _ hp
  have h3 := (ht _ hp).2
  simp only [Bool.and_eq_true] at h2
  simp only [withSub]
  simp only [lamCheck] at h1 ⊢
  split at h3
  · rename_i U hU
    simp only [lamBodyCtx] at hU
    rw [hU] at h1
    split
    · rename_i U' hU'
      have hs := lamBody_closed s c.sub h2.1 (P := P) (gt := gt)
      simp only [lamBodyCtx] at hs
      rw [hs] at hU'
      cases type_of_unique (.of_ok hgt) hGi hU' hU
      simp only at h1
      rw [substTypes_closed s c.sub h2.1, entryCtxS_closed s c.sub h2.1]
      exact h1
    · rfl
  · cases h3

/-- `lamTypedCheck` of entries without type parameters holds at any substitution. -/
theorem lamTypedCheck_withSub {N : Names} {P Pe : Program} {Gi Ge : List Inst}
    {Cc : List (LambdaEntry × LamCert)} (hcl : certClosed N Cc = true)
    (ht : lamTypedCheck N P Gi Pe Ge Cc = true) (s : List Param) :
    lamTypedCheck N P Gi Pe Ge (Cc.map (withSub s)) = true := by
  simp only [lamTypedCheck] at ht ⊢
  simp only [certClosed, List.all_eq_true, List.forall_mem_map] at hcl ht ⊢
  rintro ⟨⟨ps, b, ctx⟩, c⟩ hp
  have h1 := ht _ hp
  have h2 := hcl _ hp
  simp only [Bool.and_eq_true] at h2
  simp only [withSub]
  rw [lamBody_closed s c.sub h2.1, lamBody_closed (encParams N s) (encParams N c.sub) h2.2]
  exact h1

/-- `lamDropCheck` of entries without type parameters holds at any substitution. -/
theorem lamDropCheck_withSub {N : Names} {S : Sig} {P : Program} {Gi : List Inst}
    {Cc : List (LambdaEntry × LamCert)} (hcl : certClosed N Cc = true)
    (ht : lamDropCheck N S P Gi Cc = true) (s : List Param) :
    lamDropCheck N S P Gi (Cc.map (withSub s)) = true := by
  simp only [lamDropCheck] at ht ⊢
  simp only [certClosed, List.all_eq_true, List.forall_mem_map] at hcl ht ⊢
  rintro ⟨⟨ps, b, ctx⟩, c⟩ hp
  have h1 := ht _ hp
  have h2 := hcl _ hp
  simp only [Bool.and_eq_true] at h2
  simp only [withSub]
  rw [lamBody_closed s c.sub h2.1]
  exact h1

/-! ## The check -/

/-- The lambdas whose closures the oracle admits in the program `P` whatever their bodies are
among the entries `Ls`. -/
def _root_.Inox.Semantics.Oracle.LamsIn (O : Oracle) (P : Program) (Ls : List LambdaEntry) : Prop :=
  ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → LambdaEntry.LambdaEntry ps b ctx ∈ Ls

/-- The types of the elements without type parameters. -/
def closedElems (C : Coverage) : Types := C.elems.filter fun p => closedTy p.2

/-- What `lamsEnc_of_check` takes of a certificate `Cc` of the lambdas of the input: the encodings of
these at the coverage, among the entries `Le` of the encoded program, their types under the
instances `Gi` and `Ge` of the two programs, and that they have no type parameters. -/
def lamsEncCheck (C : Coverage) (g : List (Id × Kind) → Expr → Kind) (R0 Re : InputRead)
    (Gi Ge : List Inst) (Le : List LambdaEntry) (Cc : List (LambdaEntry × LamCert)) : Bool :=
  lamsCheckC C C.sig (closedElems C) g R0.program Gi Le Cc &&
    lamTypedCheck C.names R0.program Gi Re.program Ge Cc && certClosed C.names Cc &&
    lamDropCheck C.names C.sig.sig R0.program Gi Cc

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The closures of the lambdas of the input have encodings, from a certificate.** -/
theorem lamsEnc_of_check (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    {g : List (Id × Kind) → Expr → Kind} {Gi Ge : List Inst} {Le : List LambdaEntry}
    {Cc : List (LambdaEntry × LamCert)}
    (hGi : InstsHold R0.program Gi) (hGe : InstsHold Re.program Ge)
    (hlc : lamsEncCheck C g R0 Re Gi Ge Le Cc = true)
    (hL : O.LamsIn R0.program (Cc.map Prod.fst)) {gt : List Inst}
    (hgt : instances_ok R0.program gt gt = true) :
    LamsEnc O C R0 gt (QLDS O R0.program Re.program Le R0.sorts C.names (sigOf C)) := by
  intro ps b tys hd
  simp only [lamsEncCheck, Bool.and_eq_true] at hlc
  obtain ⟨⟨⟨hlc, hlt⟩, hcl⟩, hdc⟩ := hlc
  have h0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hF := progFit_of hb hpf hef
  have hT0 : TysAt O C.names (sigOf C).quant (TeOf (closedElems C)) (elemsAt C) [] [] :=
    ⟨fun i T hm => h0.1 i T (List.mem_of_mem_filter hm), fun i T hm => h0.2.1 i T (List.mem_of_mem_filter hm),
      h0.2.2.1, fun i T hm => h0.2.2.2 i T (List.mem_of_mem_filter hm)⟩
  have hT : TysAt O C.names (sigOf C).quant (TeOf (closedElems C)) (elemsAt C) tys (encTBs C.names tys) :=
    TysAt.of_nil hO hT0 (fun i T hm => by simpa using (List.mem_filter.1 hm).2) (tysRel_of_declared hO hW hd)
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  refine lamEnc_mono (fun ctx _ _ _ _ hq => ⟨qLt_qLD hO hF.declEnc hq, qLt_qLS hq⟩)
    (lamsCheckT_sound hO (sigOf_grows hfa) (coverCheck_sigOf hO hTW hR hok h hi hc).2.erased
      (lamsCheck_withSub hcl (lamsCheckC_sound hlc) hGi hlt (env_subst O tys) hgt) hGi hGe
      (lamTypedCheck_withSub hcl hlt (env_subst O tys))
      (lamDropCheck_withSub (S := sigOf C) hcl hdc (env_subst O tys)) hT fun ctx hm => ?_)
  obtain ⟨⟨e, c⟩, hm, he⟩ := List.mem_map.1 (hL ps b ctx hm)
  simp only at he; subst he
  exact ⟨_, List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩

end

end Inox.BagInput
