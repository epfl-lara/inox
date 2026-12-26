/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodesCheck
public import Inox.EncodesMove
public import Inox.LamCheck
public import Inox.Joined.InstComplete
public import Inox.Joined.AdmitsLams
public import Inox.Joined.HeldTypes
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
# The lambdas of the encoded program encode those of the input: the check

`encOracle_closure` (EncodedLams.lean) shows that the oracle of an encoded program admits the closures of an
encoded lambda at the types `G` of functions of the input, where the values that it captures relate to values of
the input. `encLamsCheck` decides what that needs of the lambdas of the encoded program, given by their
parameters, bodies and the types of the variables that they capture, innermost first (`LamEntry`): at each
type of `G` whose encoding is the type of the lambda, a lambda of the input encodes to it, at kinds of the
variables that it captures that `base` accepts at their types in the input, which the encoder makes their types
in the encoded program of (`encLamsCheck_sound`).
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- A lambda of a program: its parameters, its body, and the variables that it may capture with their types,
innermost first. -/
abbrev LamEntry := List Param × Expr × List Param

/-- The type of the body of the lambda `e` of the program `P`, where functions are called at the instances
`Gi`. -/
def lamBodyTy (P : Program) (Gi : List Inst) (e : LamEntry) : Option Ty :=
  tcE (pCs P) (pSs P) (instL Gi) [] (lamCtx e.1 (ctxL e.2.2)) e.2.1

theorem lamBodyTy_sound {P : Program} {Gi : List Inst} (hG : InstsHold P Gi) {ps : List Param} {b : Expr}
    {ctx : List Param} {U : Ty} (h : lamBodyTy P Gi (ps, b, ctx) = some U) :
    ∃ GT, GTOk P GT ∧ tcE (pCs P) (pSs P) GT [] (lamCtx ps (ctxL ctx)) b = some U :=
  let ⟨_, h1, hA⟩ := hG
  ⟨_, gtOk_of_instances_ok h1, tcE_mono hA _ _ _ h⟩

/-- Whether the variable `x` that the lambda `l` of the input captures has a type in its context `ctx` that
`base` accepts at its kind in `Γ`, and the encoded lambda `l'` captures `x` at the encoding of this type. -/
def capCheck (N : Inox.Bags.Names) (base : Ty → Kind → Bool) (Γ : List (Id × Kind)) (ctx ctx' : List Param)
    (l' : Expr) (x : Id) : Bool :=
  match Γ.lookup x, ctx_type ctx x, ctx_type ctx' x with
  | some k, some T, some T' => tyEq (encTy N (erase T)) (erase T') && base (erase T) k && occurs_free x l'
  | _, _, _ => false

/-- Whether the lambda `p` of the input `P0`, with the kinds of the variables that it captures, encodes to the
lambda `e'` at the type `ts → u` of functions of the kinds `ks` and `k`. -/
def encLamCheck (P0 : Program) (Gi : List Inst) (N : Inox.Bags.Names) (S : CSig) (Te : Types)
    (g : List (Id × Kind) → Expr → Kind) (base : Ty → Kind → Bool) (ts : List Ty) (u : Ty) (ks : List Kind)
    (k : Kind) (e' : LamEntry) (p : LambdaEntry × LamCert) : Bool :=
  match p.1 with
  | .LambdaEntry ps b ctx =>
    tysEq (erase_all (param_types ps)) ts && (lamBodyTy P0 Gi (ps, b, ctx)).any (tyEq · u) &&
      encodesCheck N S Te g p.2.cl p.2.ctx (.Lambda ps b) (.Lambda e'.1 e'.2.1) (.fn ks k) p.2.u &&
      (fvE (.Lambda ps b)).all (capCheck N base p.2.ctx ctx e'.2.2 (.Lambda e'.1 e'.2.1)) &&
      (!S.sig.cmpArgs ks || argTyCheck N S Te (.TupleType (param_types ps)) (.tuple ks))

/-- Whether, at each type of functions of `G` that the encoder makes the type of a lambda of `es` of the
encoded program `P` of, a lambda of `Cc` of the input `P0` encodes to it. -/
def encLamsCheck (P0 P : Program) (Gi Ge : List Inst) (N : Inox.Bags.Names) (S : CSig) (Te : Types)
    (g : List (Id × Kind) → Expr → Kind) (base : Ty → Kind → Bool) (Cc : List (LambdaEntry × LamCert))
    (G : List (Ty × Kind)) (es : List LamEntry) : Bool :=
  G.all fun p => match p with
    | (.FunctionType ts u, .fn ks k) =>
      tysEq (encTys N ts) (encTys N ts) && tyEq (encTy N u) (encTy N u) && es.all fun e =>
        !(tysEq (erase_all (param_types e.1)) (encTys N ts) &&
          match lamBodyTy P Ge e with | some U => tyEq U (encTy N u) | none => true) ||
        Cc.any (encLamCheck P0 Gi N S Te g base ts u ks k e)
    | _ => false

/-- Whether the values of each lambda of `es` whose type the encoder doesn't make of a type of `G` hold no functions. -/
def otherLamsCheck (P : Program) (Ge : List Inst) (N : Inox.Bags.Names) (G : List (Ty × Kind)) (es : List LamEntry) :
    Bool :=
  let A := fnFree P
  es.all fun e => match lamBodyTy P Ge e with
    | some U => noFnTy A.contains U || G.any fun p => match p.1 with
      | .FunctionType ts u => tysEq (erase_all (param_types e.1)) (encTys N ts) && tyEq U (encTy N u)
      | _ => false
    | none => false

theorem otherLamsCheck_sound {P : Program} {Ge : List Inst} (hGe : InstsHold P Ge) {N : Inox.Bags.Names}
    {G : List (Ty × Kind)} {es : List LamEntry} (h : otherLamsCheck P Ge N G es = true) {ps : List Param} {b : Expr}
    {ctx : List Param} (he : (ps, b, ctx) ∈ es) {U : Ty} (hb : BodyTyped P ctx ps b U)
    (hG : ¬∃ T k, (T, k) ∈ G ∧ .FunctionType (erase_all (param_types ps)) (erase U) = encTy N T) {ts : List Ty} {u : Ty} :
    ¬Held P (.FunctionType ts u) (erase U) := fun hh => by
  have h := List.all_eq_true.1 h _ he
  dsimp only at h
  split at h
  · next U' hl =>
    obtain ⟨_, g1, h1⟩ := lamBodyTy_sound hGe hl
    obtain ⟨_, g2, h2⟩ := hb
    cases tcE_unique_gt g1 g2 h1 h2
    rw [not_held (fnFree_ok P) hh, Bool.false_or] at h
    obtain ⟨⟨T, k⟩, hm, h⟩ := List.any_eq_true.1 h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact hG ⟨_, _, hm, by rw [encTy, tysEq_eq h.1, tyEq_eq h.2]⟩
    · cases h
  · cases h

/-- **The soundness of `encLamsCheck`**: an entry of the encoded program whose type is the encoding of a type
of functions of `G` is the encoding of a lambda of the input of this type, and captures variables whose types are
the encodings of those of the variables that this lambda captures. -/
theorem encLamsCheck_sound {P0 P : Program} {Gi Ge : List Inst} (hGi : InstsHold P0 Gi) (hGe : InstsHold P Ge)
    {N : Inox.Bags.Names} {S : CSig} {S0 : Sig} (hS : S.sig.Grows S0) {Te : Types}
    {g : List (Id × Kind) → Expr → Kind} {base : Ty → Kind → Bool} {Cc : List (LambdaEntry × LamCert)}
    {G : List (Ty × Kind)} {es : List LamEntry} (h : encLamsCheck P0 P Gi Ge N S Te g base Cc G es = true)
    {ps' : List Param} {b' : Expr} {ctx' : List Param} (he : (ps', b', ctx') ∈ es) {ts : List Ty} {u : Ty}
    {ks : List Kind} {k : Kind} (hm : (.FunctionType ts u, .fn ks k) ∈ G) (hu : erase u = u)
    (hps : erase_all (param_types ps') = encTys N ts) (hb : BodyTyped P ctx' ps' b' (encTy N u)) :
    ∃ ps b ctx c, (LambdaEntry.LambdaEntry ps b ctx, c) ∈ Cc ∧ erase_all (param_types ps) = ts ∧
      BodyTyped P0 ctx ps b u ∧
      Encodes N S0 (TeOf Te) c.cl (fun x => c.ctx.lookup x) (.Lambda ps b) (.Lambda ps' b') (.fn ks k) c.u ∧
      (S0.cmpArgs ks = true → ArgTy S0 N (TeOf Te) (.TupleType (param_types ps)) (.tuple ks)) ∧
      ∀ x, occurs_free x (.Lambda ps b) = true → ∃ kx T T', c.ctx.lookup x = some kx ∧ ctx_type ctx x = some T ∧
        ctx_type ctx' x = some T' ∧ encTy N (erase T) = erase T' ∧ base (erase T) kx = true ∧
        occurs_free x (.Lambda ps' b') = true := by
  have h := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨r1, r2⟩, h⟩ := h
  have h := h _ he
  have hbt : (match lamBodyTy P Ge (ps', b', ctx') with | some U => tyEq U (encTy N u) | none => true) = true := by
    cases hl : lamBodyTy P Ge (ps', b', ctx') with
    | none => rfl
    | some U =>
      obtain ⟨_, g1, h1⟩ := lamBodyTy_sound hGe hl
      obtain ⟨_, g2, h2⟩ := hb
      have := tcE_unique_gt g1 g2 h1 h2
      rw [erase_enc, hu] at this
      rw [this]; exact r2
  rw [hps, r1, hbt] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨⟨⟨ps, b, ctx⟩, c⟩, hl, hc⟩ := h
  simp only [encLamCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  refine ⟨ps, b, ctx, c, hl, tysEq_eq h1, ?_, (encodesCheck_sound h3).grow hS, fun hcmp => ?_, fun x hx => ?_⟩
  · cases hl : lamBodyTy P0 Gi (ps, b, ctx) with
    | none => rw [hl] at h2; cases h2
    | some U =>
      rw [hl] at h2
      cases tyEq_eq (by simpa using h2)
      unfold BodyTyped
      rw [hu]
      exact lamBodyTy_sound hGi hl
  · rw [hS.cmpArgs] at hcmp
    exact (argTyCheck_sound _ (Nat.lt_succ_self _) (h5.resolve_left (by simp [hcmp]))).grow hS
  · have h := h4 x (fvE_sound _ hx)
    unfold capCheck at h
    split at h
    · next kx T T' e1 e2 e3 =>
      simp only [Bool.and_eq_true] at h
      exact ⟨kx, T, T', e1, e2, e3, tyEq_eq h.1.1, h.1.2, h.2⟩
    · cases h

end Inox.BagInput
