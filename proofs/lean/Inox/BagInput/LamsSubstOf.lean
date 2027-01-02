/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.LamsPoly
public import Inox.BagInput.UnintTypes
public import Inox.BagInput.GenericCopies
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
# The bodies of lambdas with type parameters under substitutions

`LamsCert.Subst` asks, of each entry of a certificate of lambdas with type parameters, what
`LamSubst` asks: the type of the body at a substitution `σ`, under any table of instances, is the
image of its type at `[]` (`lamSubst_of`, from `TypeOfSubst.type_of_at_subst`), and the encoded body
has at the encoded substitution the encoding of that type (from `TypeOfSubst.type_of_at_subst_exists`
and `erase_subst_enc`).

What it takes:
- the functions and constructors of both programs mention only their own type parameters
  (`TypeOfSubst.closedCheck`);
- the instances of the uninterpreted functions of both inputs mention no type parameters
  (`groundSigs`), so that a substitution keeps them;
- the comparisons that the type checker makes in the encoded body, and in the bodies of the instances
  that it calls, pass at the encoded substitution (`LamEncCmp`), where the body is typed at `σ`.

`lamsSubstCheck` checks all three. The comparisons of an encoded body pass at every encoded
substitution where its types have no type parameters (`TypeOfSubst.gcmpE`, `TypeOfSubst.gBodies`), or
where the input body has no `PropAssume` and the type parameters of the types that the encoded body and
the bodies of the instances of the encoded input check are among those that the same kind of check of
the input body reads (`lamCmpCheck`, `checkedTps`; an equality of the input also gives a comparison):
the input body is typed at `σ`, so its checks pass at the images of these (`TypeOfSubst.cmp_checked`
and the others), and the encodings of these images pass the checks in the encoded program
(`TypeOfSubst.cmp_enc` and the others). `LamsCert.subst_of_check` gives `LamsCert.Subst` from
computable checks alone.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- What the certificate gives for the lambdas of the input that `value-checks` lists: the entries
of the encoded program, each entry of the input with its encoding, those with type parameters apart with
these (`poly`), the other lambdas of the input with their encodings (`more`), which no function of the input has, and
the instances under which the bodies of the two programs type check. -/
structure LamsCert where
  entries : List LambdaEntry
  certs : List (LambdaEntry × LamCert)
  poly : List (LambdaEntry × List Id × LamCert)
  more : List (LambdaEntry × LamCert)
  inst : List Inst
  instE : List Inst

/-- The instances under which the bodies of the lambdas of the input type check: those of the certificate
and of the uninterpreted functions of the input. -/
def LamsCert.insts (LC : LamsCert) (C : Coverage) (R0 : InputRead) : List Inst :=
  LC.inst ++ sigInsts (inSigs C R0)

/-- The instances under which the bodies of the lambdas of the encoded input type check. -/
def LamsCert.instsE (LC : LamsCert) (C : Coverage) (R0 Re : InputRead) : List Inst :=
  LC.instE ++ sigInsts (encSigs C R0 Re)

/-- The entries of the input of a certificate. -/
def LamsCert.lams (LC : LamsCert) : List LambdaEntry := LC.certs.map Prod.fst ++ LC.poly.map Prod.fst

/-- What the encodings of the lambdas with type parameters ask of the typing of their bodies under
substitutions (`LamSubst`). -/
def LamsCert.Subst (LC : LamsCert) (C : Coverage) (R0 Re : InputRead) : Prop :=
  ∀ ps b ctx xs c, (LambdaEntry.LambdaEntry ps b ctx, xs, c) ∈ LC.poly →
    LamSubst C.names R0.program Re.program (LC.insts C R0) ps b ctx c

/-- The context of the body of an entry is `TypeOfSubst.bodyCtx`. -/
theorem lamBodyCtx_eq (sub ps ctx : List Param) : lamBodyCtx sub ps ctx = TypeOfSubst.bodyCtx sub ps ctx := rfl

/-- What `LamSubst` asks of the comparisons of the encoded body of an entry `(ps, b, ctx)` with the
certificate `c`: where the body is typed at a declared substitution `σ` under some table of instances,
the comparisons that the type checker makes in the encoded body under `Ge` at `[]`, and in the bodies of
the instances of `Ge`, pass at the encoded substitution. -/
def LamEncCmp (N : Bags.Names) (Pi Pe : Program) (Ge : List Inst) (ps : List Param) (b : Expr)
    (ctx : List Param) (c : LamCert) : Prop :=
  ∀ σ : List Param, declared_params (program_sorts Pi) σ = true → ∀ gt0 U, instances_ok Pi gt0 gt0 = true →
    type_of Pi gt0 σ (lamBodyCtx σ ps ctx) b = some U →
    TypeOfSubst.cmpE Pe Ge [] (encParams N σ) (lamBodyCtx [] c.ps' (encParams N ctx)) c.body' = true ∧
      TypeOfSubst.BodiesCmp Pe Ge (encParams N σ)

section
variable {N : Bags.Names} {Pi Pe : Program} {Gi Ge Gia Gea : List Inst}

/-- **The body of an entry keeps its type under substitutions** (`LamSubst`), where both tables are
within tables of instances, both programs are closed (`closedCheck`), the encoded program declares the
encodings of declared types, and the comparisons of the encoded body pass at the encoded
substitutions (`LamEncCmp`). -/
theorem lamSubst_of (hcl : TypeOfSubst.closedCheck Pi = true) (hcle : TypeOfSubst.closedCheck Pe = true)
    (hwi : TypeOfSubst.Within Pi Gi Gia) (hgi : TypeOfSubst.Ground Gi)
    (hwe : TypeOfSubst.Within Pe Ge Gea) (hge : TypeOfSubst.Ground Ge)
    (hD : ∀ t, declared_type (program_sorts Pi) t = true → declared_type (program_sorts Pe) (encTy N t) = true)
    {ps : List Param} {b : Expr} {ctx : List Param} {c : LamCert} (hsub : c.sub = [])
    (ht : lamTypedCheck N Pi Gi Pe Ge [(.LambdaEntry ps b ctx, c)] = true)
    (hE : LamEncCmp N Pi Pe Ge ps b ctx c) :
    LamSubst N Pi Pe Gi ps b ctx c := by
  intro U0 hU0 σ
  have hrel : ∀ gt0 U, instances_ok Pi gt0 gt0 = true → type_of Pi gt0 σ (lamBodyCtx σ ps ctx) b = some U →
      U = erase (subst_type σ U0) := fun gt0 U hok0 hU =>
    (TypeOfSubst.type_of_at_subst hwi.sigOk hwi.arity hwi.interpOk hgi hok0 hcl hU0 hU).1
  refine ⟨hrel, fun hd gt0 U hok0 hU => ?_⟩
  -- the encoded body at `[]`
  simp only [lamTypedCheck, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, hsub] at ht
  obtain ⟨-, ht⟩ := ht
  rw [hU0] at ht
  have hte := optTyIs_eq ht
  simp only [encParams] at hte
  obtain ⟨hc, hb⟩ := hE σ hd gt0 U hok0 hU
  obtain ⟨ge, hge, hT⟩ := TypeOfSubst.type_of_at_subst_exists hwe hcle hge
    (Inox.Encoded.encParams_decl hD σ hd) hb hc hte
  refine ⟨ge, hge, ?_⟩
  rw [hrel gt0 U hok0 hU]
  rw [lamBodyCtx_eq, hT, erase_subst_enc]

end

/-- **The check of the comparisons of the encoded body of an entry with the type parameters `xs`**:
the types that the encoded body and the bodies of the instances of `Ge` compare have no type
parameters, or the body has no `PropAssume` and the type parameters of these types are among those that
the checks of the body read, for the same kind of check (`checkedTps`). -/
def lamCmpCheck (N : Bags.Names) (Pi : Program) (Gi : List Inst) (Pe : Program) (Ge : List Inst)
    (ps : List Param) (b : Expr) (ctx : List Param) (xs : List Id) (c : LamCert) : Bool :=
  (TypeOfSubst.gcmpE Pe Ge [] (lamBodyCtx [] c.ps' (encParams N ctx)) c.body' && TypeOfSubst.gBodies Pe Ge) ||
    (!anyE TypeOfSubst.isPA (fun _ => false) b &&
      TypeOfSubst.cmpF Pe Ge [] (chkMaps (checkedTps Pi Gi (lamBodyCtx [] ps ctx) b xs) fun _ => false)
          (lamBodyCtx [] c.ps' (encParams N ctx)) c.body' &&
        TypeOfSubst.bodiesF Pe Ge (chkMaps (checkedTps Pi Gi (lamBodyCtx [] ps ctx) b xs) fun _ => false))

section
variable {N : Bags.Names} {inv bi eq : Id} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {fs' : List FunDef}
  {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation} {eqv2 : FunctionEquality}
  {ft2 : FunctionTypes} {Gi Gia Ge : List Inst}

/-- **`lamCmpCheck` gives `LamEncCmp`**, where the encoded program fits the input (`ProgFit`) and the
body is typed at `[]` under a table within a table of instances. -/
theorem lamEncCmp_of (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hcl : TypeOfSubst.closedCheck (.Program fs cs ss is eqv ft) = true)
    (hwi : TypeOfSubst.Within (.Program fs cs ss is eqv ft) Gi Gia) (hgi : TypeOfSubst.Ground Gi)
    {ps : List Param} {b : Expr} {ctx : List Param} {xs : List Id} {c : LamCert} {U0 : Ty}
    (hU0 : type_of (.Program fs cs ss is eqv ft) Gi [] (lamBodyCtx [] ps ctx) b = some U0)
    (h : lamCmpCheck N (.Program fs cs ss is eqv ft) Gi (.Program fs' cs' ss' is2 eqv2 ft2) Ge ps b ctx xs c =
      true) :
    LamEncCmp N (.Program fs cs ss is eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) Ge ps b ctx c := by
  intro σ hd gt0 U hok0 hU
  simp only [lamCmpCheck, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨h1, h2⟩ | ⟨⟨hpa, h1⟩, h2⟩
  · exact ⟨TypeOfSubst.gcmpE_sound h1 _, TypeOfSubst.gBodies_sound h2 _⟩
  have hb := (TypeOfSubst.type_of_at_subst hwi.sigOk hwi.arity hwi.interpOk hgi hok0 hcl hU0 hU).2 hpa
  have hC := chkTo_checked hF (xs := xs) hb hd (q := fun _ => false) fun _ h => nomatch h
  exact ⟨TypeOfSubst.cmpF_cmpE hC _ _ h1, TypeOfSubst.bodiesF_sound hC h2⟩

end

/-- **The check that the bodies of the lambdas with type parameters keep their types under
substitutions**: both programs are closed (`closedCheck`), the uninterpreted functions of both inputs have
types without type parameters (`groundSigs`), and the comparisons of each encoded body pass at every
encoded substitution where the body is typed (`lamCmpCheck`). It holds where no lambda has type
parameters. -/
def lamsSubstCheck (C : Coverage) (R0 Re : InputRead) (LC : LamsCert) : Bool :=
  LC.poly.isEmpty || TypeOfSubst.closedCheck R0.program && TypeOfSubst.closedCheck Re.program &&
    groundSigs (inSigs C R0) && groundSigs (encSigs C R0 Re) &&
    LC.poly.all fun p => match p.1 with
      | .LambdaEntry ps b ctx => lamCmpCheck C.names R0.program (LC.insts C R0) Re.program
          (LC.instsE C R0 Re) ps b ctx p.2.1 p.2.2

section
variable {L : BagLink} {C : Coverage} {LC : LamsCert} {R0 Re : InputRead}

/-- **`LamsCert.Subst` from the checks**: `lamsSubstCheck`, where the definitions of the encoded input are
encodings, and the instances that the bodies of the lambdas call are within tables of instances. -/
theorem LamsCert.subst_of_check
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hwi : ∃ G, TypeOfSubst.Within R0.program (LC.insts C R0) G)
    (hwe : ∃ G, TypeOfSubst.Within Re.program (LC.instsE C R0 Re) G)
    (hli : relInstsOk R0.program (inSigs C R0) LC.inst = true)
    (hle : relInstsOk Re.program (encSigs C R0 Re) LC.instE = true)
    (hlq : lamsPolyCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
      LC.entries LC.poly = true)
    (h : lamsSubstCheck C R0 Re LC = true) : LC.Subst C R0 Re := by
  simp only [lamsSubstCheck, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with h | ⟨⟨⟨⟨hcl0, hcle⟩, hgri⟩, hgr⟩, hp⟩
  · intro ps b ctx xs c hm
    rw [h] at hm
    cases hm
  obtain ⟨Gia, hwi⟩ := hwi
  obtain ⟨Gea, hwe⟩ := hwe
  have hgi : TypeOfSubst.Ground (LC.insts C R0) := by
    simp only [relInstsOk_def, Bool.and_eq_true] at hli
    exact ground_of hli.1 hgri
  have hge : TypeOfSubst.Ground (LC.instsE C R0 Re) := by
    simp only [relInstsOk_def, Bool.and_eq_true] at hle
    exact ground_of hle.1 hgr
  have hF := progFit_of hb hpf hef
  intro ps b ctx xs c hm
  have hc := List.all_eq_true.1 hp _ hm
  have hpc := List.all_eq_true.1 hlq _ hm
  simp only [lamPolyCheck, Bool.and_eq_true, List.isEmpty_iff] at hpc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, -⟩, htc0⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hpc
  have htc := htc0
  simp only [lamTypedCheck, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, hsub] at htc
  obtain ⟨-, htc⟩ := htc
  cases hU0 : type_of R0.program (LC.insts C R0) [] (lamBodyCtx [] ps ctx) b with
  | none => rw [hU0] at htc; cases htc
  | some U0 => exact lamSubst_of hcl0 hcle hwi hgi hwe hge hF.declEnc hsub htc0 (lamEncCmp_of hF hcl0 hwi hgi hU0 hc)

end

end Inox.BagInput
