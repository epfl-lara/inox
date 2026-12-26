/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.DfltEnc
public import Inox.ValueEncodes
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
# Default functions of the encoded program encode default functions of the input

A function of the encoded program whose body is a default expression (`dfltE`) of an encoded type is
the encoding of a function that checks in the input (`rel_dflt`), whose body is a default expression too.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Joined

/-- **Default functions encode default functions**: the function of the encoded program of the
parameters `encTys N Ts` whose body `b'` is a default expression of `encTy N U`, where its variables have
values of the type parameters, relates to a function of the input that checks at the type. -/
theorem rel_dflt {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {K : EncCfg}
    {cs cs' : List Constructor} {ss ss' : List ADTSort} {D : List (Id × Id)} {gt gt' : List Inst}
    (hD : DfltBack N cs cs' ss ss' gt gt' D)
    {L : List Id} {fs fs' : List FunDef} {is is' : List Interpretation} {eqs eqs' : FunctionEquality}
    {ft ft' : FunctionTypes} {Ls : List LambdaEntry} {n : Nat} {Ts : List Ty} {U A' : Ty}
    {b' : Expr} {ctx' : List Param} {seen : List Ty} (hTs : erase_all Ts = Ts) (hU : erase U = U)
        (hdU : declared_type ss U = true)
    (h' : dfltE cs' ss' D L n (encTys N seen) (encTy N U) = some b')
    (ht : type_of (.Program fs' cs' ss' is' eqs' ft') gt' [] ctx' b' = some A')
    {vs' : List Binding} (hv : ∀ a, L.contains a = true → occurs_free (dfltN a) b' = true →
      ∃ m, lookup_var vs' (dfltN a) = .Ok (.GenericV a m))
    (htp : ∀ a n, Rel O P N R E T0 S (K.tparam a) (.GenericV a n) (.GenericV a n))
    (hpure : ∀ ps b vars, value_checks O (Pin fs cs ss is eqs ft) gt Ls (.FunctionType Ts U)
        (.ClosureV ps b (.Env [] vars)) = true →
      PureEnc O N S T0 K cs ss (Pin fs cs ss is eqs ft) gt Ls U ps b [] vars) :
    ∃ f, value_checks O (Pin fs cs ss is eqs ft) gt Ls (.FunctionType Ts U) f = true ∧
      Rel O P N R E T0 S (kindOf K (.FunctionType Ts U)) f
        (.ClosureV ((encTys N Ts).map (.Param "$x")) b' (.Env [] vs')) := by
  classical
  obtain ⟨b, hb, he⟩ := dfltE_enc (K := K) (P := Pin fs cs ss is eqs ft) (gt := gt) (sub := []) hD.toCtorsBack n
    (seen := seen) hU hdU h'
  have hocc := fun x => dfltE_occurs (x := x) hD.toCtorsBack n (seen := seen) hU hdU hb h'
  let g : Id → Int := fun a => if h : ∃ m, lookup_var vs' (dfltN a) = .Ok (.GenericV a m) then h.choose else 0
  have hck := value_checks_dflt (O := O) hD (fs := fs) (is := is) (eqs := eqs) (ft := ft) (gt := gt) (Ls := Ls)
    hTs hU hdU hb h' ht g
  refine ⟨_, hck, ?_⟩
  have hL : DfltVars L (append_params (zip_params (param_ids (Ts.map (.Param "$x"))) Ts) (dfltParams L)) :=
    (dfltVars_params L).params Ts Ts
  obtain ⟨t1, p1⟩ := dfltE_typed hD (fs := fs) (is := is) (eqs := eqs) (ft := ft) (gt := gt) n
      (seen := seen) hU hdU hb h'
    hL ht
  obtain ⟨hbd, -, hdp, hcap⟩ := dfltEnv_checks O (Pin fs cs ss is eqs ft) gt Ls g L
  have hc : bodyCtx [] (dfltParams L) (Ts.map (.Param "$x")) =
      append_params (zip_params (param_ids (Ts.map (.Param "$x"))) Ts) (dfltParams L) := by
    simp only [bodyCtx, param_types_dflt, erase_substs_nil, hTs]
  have hbt : type_of (Pin fs cs ss is eqs ft) gt [] (bodyCtx [] (dfltParams L) (Ts.map (.Param "$x"))) b =
      some U := by
    rw [hc]; exact t1
  obtain ⟨hg, hbo, Te, hTy, hF, hArg⟩ := hpure _ b _ hck (dfltParams L)
    ⟨p1, rfl, hdp _, hbd, hcap, by rw [hU]; exact hbt⟩
  have hT : type_of (Pin fs cs ss is eqs ft) gt [] (dfltParams L) (.Lambda (Ts.map (.Param "$x")) b) =
      some (.FunctionType Ts U) := by
    rw [type_of, show type_of (.Program fs cs ss is eqs ft) gt [] (append_params (zip_params
      (param_ids (Ts.map (.Param "$x"))) (erase_all (subst_types [] (param_types (Ts.map (.Param "$x"))))))
      (dfltParams L)) b = some U from hbt]
    simp only [param_types_dflt, erase_substs_nil, hTs]
  have hr := closure_rel (R := R) (E := E) (P := P) (vars' := vs') hF hT hg hbo hTy hArg fun x t hx hct => by
    have key : ∀ L', ctx_type (dfltParams L') x = some t → ∃ a ∈ L', x = dfltN a ∧ t = .TypeParameter a := by
      intro L'
      induction L' with
      | nil => intro h; cases h
      | cons a L' ih =>
        intro h
        simp only [dfltParams, List.map_cons, ctx_type] at h
        split at h
        · next e => cases h; exact ⟨a, .head _, e, rfl⟩
        · obtain ⟨c, hc, h⟩ := ih h; exact ⟨c, .tail _ hc, h⟩
    obtain ⟨a, ha, rfl, rfl⟩ := key L hct
    have hLa : L.contains a = true := by simpa using ha
    have hfp : occurs_free_params (dfltN a) (Ts.map (.Param "$x")) = false :=
      fv_dflt_params (hTs ▸ Inox.Local.fv_erase_all _ _)
    simp only [occurs_free, hfp, Bool.false_or, Bool.and_eq_true] at hx
    have hex := hv a hLa (by rw [hocc]; exact hx.2)
    have hga : lookup_var vs' (dfltN a) = .Ok (.GenericV a (g a)) := by
      simp only [g, dite_eq_left hex]; exact hex.choose_spec
    exact ⟨_, _, lookup_dfltEnv g hLa, hga, htp a _⟩
  have hbn : encLamBody N K (Pin fs cs ss is eqs ft) gt [] (bodyCtx [] (dfltParams L) (Ts.map
      (.Param "$x"))) b = b' := by
    have hUb : ∀ t, U ≠ .BagType t := by
      rintro t rfl
      cases n with
      | zero => cases h'
      | succ n => simp only [encTy, dfltE, hD.wbag] at h'; split at h' <;> cases h'
    rcases encLamBody_cases N K (Pin fs cs ss is eqs ft) gt [] (bodyCtx [] (dfltParams L) (Ts.map
        (.Param "$x"))) b with
      hl | ⟨t, _, h, _⟩
    · rw [hl, hc]; exact (he _ hL).symm
    · rw [hbt] at h; cases h; exact absurd rfl (hUb t)
  rw [← encParams_dflt, ← hbn]
  exact hr

end Inox.Encoded
