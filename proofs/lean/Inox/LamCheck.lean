/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueEncodes
public import Inox.EncodesCheck
public import Inox.EncodesMove
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of the lambdas of the input, from a check

`lamsCheck` checks, for each entry `(ps, b, ctx)` of the lambdas `L` of the input, an entry of a
certificate: the encoded lambda `.Lambda ps' b'`, the context `Γ` of its `Encodes` derivation and
its flags, at an instantiation of its type parameters. The check runs `encodesCheck` at the kind of the type of the closures of the entry, asks
that `Γ` give the captured variables the kinds of their types in the entry's context, that the
arguments have no comparisons (`S.cmpArgs`), and that the encoded program's lambdas `Le` list the
encoded lambda with the encoded context.

Each entry of the certificate is at one instantiation of the lambda's type parameters: the
substitution `sub` that the closures' type bindings make (`env_subst`), so that the check computes
the kinds of the closures' types. `lamsCheck_sound` gives `LamEnc` for the closures whose type
bindings make an instantiation that the certificate lists, with `QLe Le`: the encoded entry is one of
`Le`. With `Le` the lambdas of the encoded program, its closures of the encoded lambdas check there
by the entry.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Input

/-- What a certificate gives for an entry of the lambdas at an instantiation: the substitution
`sub` of its type parameters (that of the closures' type bindings, `env_subst`), the encoded
parameters and body, the context of the derivation, and the flags `cl` and `u` of `Encodes`. -/
structure LamCert where
  sub : List Param
  ps' : List Param
  body' : Expr
  ctx : List (Id × Kind)
  cl : Bool
  u : Bool

/-- The context in which `value_checks` checks the captured values of a closure of an entry, as
the substitution of its type bindings makes it. -/
abbrev entryCtxS (sub : List Param) (ctx : List Param) : List Param :=
  zip_params (param_ids ctx) (erase_all (subst_params sub ctx))

theorem entryCtx_eq (O : Oracle) (tys : List TypeBinding) (ctx : List Param) :
    entryCtx O tys ctx = entryCtxS (env_subst O tys) ctx := rfl

/-- The encoded entries of the encoded program are those of `Le`, with the encoded context, and the
closures' type bindings are the encoded ones. -/
def QLe (N : Names) (Le : List LambdaEntry) (_ps : List Param) (_b : Expr) (ctx : List Param)
    (tys : List TypeBinding) (ps' : List Param) (b' : Expr) (tys' : List TypeBinding) : Prop :=
  tys' = encTBs N tys ∧ mem_lambda ps' b' (encParams N ctx) Le = true

/-- The check of one entry of the lambdas against an entry of the certificate, at its
instantiation. -/
noncomputable def lamCheck (N : Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind) (K : EncCfg)
    (P : Program) (gt : List Inst) (Le : List LambdaEntry) (ps : List Param) (b : Expr)
    (ctx : List Param) (c : LamCert) : Bool :=
  match type_of P gt c.sub (append_params (zip_params (param_ids ps)
      (erase_all (subst_types c.sub (param_types ps)))) (entryCtxS c.sub ctx)) b with
  | some U =>
    encodesCheck N S Te g c.cl c.ctx (.Lambda ps b) (.Lambda c.ps' c.body')
        (kindOf K (.FunctionType (erase_all (subst_types c.sub (param_types ps))) U)) c.u &&
      c.ctx.all (fun p => match ctx_type (entryCtxS c.sub ctx) p.1 with
        | some t => kindEq (kindOf K t) p.2
        | none => false) &&
      (!S.sig.cmpArgs (kindsOf K (erase_all (subst_types c.sub (param_types ps)))) ||
        argTyCheck N S Te (.TupleType (param_types ps))
          (.tuple (kindsOf K (erase_all (subst_types c.sub (param_types ps)))))) &&
      mem_lambda c.ps' c.body' (encParams N ctx) Le
  | none => true

/-- The check of the entries of a certificate, each an entry of the lambdas at an instantiation. -/
noncomputable def lamsCheck (N : Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind)
    (K : EncCfg) (P : Program) (gt : List Inst) (Le : List LambdaEntry)
    (C : List (LambdaEntry × LamCert)) : Bool :=
  C.all fun p => match p.1 with
    | .LambdaEntry ps b ctx => lamCheck N S Te g K P gt Le ps b ctx p.2

theorem mem_lambda_mem {ps : List Param} {b : Expr} {ctx : List Param} :
    ∀ {L : List LambdaEntry}, mem_lambda ps b ctx L = true → LambdaEntry.LambdaEntry ps b ctx ∈ L
  | [], h => by simp [mem_lambda] at h
  | .LambdaEntry qs c d :: rest, h => by
    simp only [mem_lambda, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_lambda_mem h)

theorem lookup_mem_of_eq {x : Id} {k : Kind} : ∀ {Γ : List (Id × Kind)}, Γ.lookup x = some k → (x, k) ∈ Γ
  | [], h => by simp at h
  | (y, k') :: Γ, h => by
    by_cases hxy : x = y
    · subst hxy; simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have : (x == y) = false := by simpa using hxy
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem_of_eq h)

/-- What `lamCheck` decides of the arguments of a lambda whose functions are compared: they are of
types of `ArgTy`. -/
theorem lamArgs_of {O : Oracle} (hO : O.Sound) {N : Names} {S : CSig} {S0 : Sig} (hS : S.sig.Grows S0) {Te : Types}
    {T0 : Nat → Ty} (he : ∀ i, erase (T0 i) = T0 i) {K : EncCfg} {tys tys' : List TypeBinding}
    (hTy : TysAt O N S0.quant (TeOf Te) T0 tys tys') {sub ps : List Param} {ts : List Ty}
    (hpts : erase_all (subst_types sub (param_types ps)) = erase_all ts)
    (h : S.sig.cmpArgs (kindsOf K (erase_all (subst_types sub (param_types ps)))) = false ∨
      argTyCheck N S Te (.TupleType (param_types ps))
        (.tuple (kindsOf K (erase_all (subst_types sub (param_types ps))))) = true)
    (hc : S0.cmpArgs (kindsOf K ts) = true) :
    ArgTy S0 N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
      (.tuple (kindsOf K ts)) := by
  rw [hpts, kindsOf_erase] at h
  rcases h with h | h
  · rw [hS.cmpArgs, h] at hc; cases hc
  · exact (argTy_resolved hO he (S.keysK.at hO N T0) hTy (argTyCheck_sound _ (Nat.lt_succ_self _) h)).grow hS

/-- The check gives the encodings of the closures of the lambdas of `L` whose type bindings are
an instantiation that the certificate lists for each entry of the lambda, with encoded entries in
`Le`, given the relation of the type bindings to their encodings. -/
theorem lamsCheck_sound {O : Oracle} (hO : O.Sound) {N : Names} {S : CSig} {S0 : Sig}
    (hS : S.sig.Grows S0) {Te : Types} {T0 : Nat → Ty} (he : ∀ i, erase (T0 i) = T0 i)
    {g : List (Id × Kind) → Expr → Kind} {K : EncCfg} {P : Program} {gt : List Inst}
    {Le L : List LambdaEntry} {C : List (LambdaEntry × LamCert)}
    (h : lamsCheck N S Te g K P gt Le C = true) {ps : List Param} {b : Expr} {tys : List TypeBinding}
    (hTy : TysAt O N S0.quant (TeOf Te) T0 tys (encTBs N tys))
    (hin : ∀ ctx, mem_lambda ps b ctx L = true →
      ∃ c, (LambdaEntry.LambdaEntry ps b ctx, c) ∈ C ∧ c.sub = env_subst O tys) :
    LamEnc O N S0 T0 K P gt L (QLe N Le) ps b tys := by
  intro ctx ts u hm _ hpts hty
  obtain ⟨c, hcm, hcs⟩ := hin ctx hm
  simp only [lamsCheck, List.all_eq_true] at h
  have hc := h _ hcm
  simp only at hc
  rw [entryCtx_eq, ← hcs] at hty
  rw [← hcs] at hpts
  simp only [lamCheck, hty, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨henc, hctx⟩, hcmp⟩, hle⟩ := hc
  have hk : kindOf K (.FunctionType (erase_all (subst_types c.sub (param_types ps))) (erase u)) =
      kindOf K (.FunctionType ts u) := by
    rw [hpts]; simp only [kindOf, kindsOf_erase, kindOf_erase]
  rw [hk] at henc
  refine ⟨TeOf Te, c.cl, c.u, fun x => c.ctx.lookup x, c.ps', c.body', encTBs N tys,
    (encodesCheck_sound henc).grow hS, hTy, lamArgs_of hO hS he hTy hpts hcmp, fun x kx hx _ => ?_, rfl, hle⟩
  · have hm' := List.all_eq_true.1 hctx _ (lookup_mem_of_eq hx)
    rw [entryCtx_eq, ← hcs]
    split at hm'
    · rename_i t ht; exact ⟨t, ht, kindEq_eq hm'⟩
    · cases hm'

/-- Types of elements without type parameters relate any type bindings that `TysRel` takes to their
encodings as they relate the empty ones. -/
theorem TysAt.of_nil {O : Oracle} (hO : O.Sound) {N : Names} {Q : Nat → Bool} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} (h0 : TysAt O N Q Te T0 [] []) (hc : ∀ i T, Te i T → closedTy T = true)
    {tys : List TypeBinding} (hn : TysRel N tys (encTBs N tys)) : TysAt O N Q Te T0 tys (encTBs N tys) :=
  TysAt.of hO (fun i T hT => by
    rw [resolve_closed hO tys T (hc i T hT), ← resolve_closed hO [] T (hc i T hT)]
    exact h0.1 i T hT) (fun i T hT hq => by
    rw [resolve_closed hO tys T (hc i T hT), ← resolve_closed hO [] T (hc i T hT)]
    exact h0.2.2.2 i T hT hq) hn

end Inox.Encoded
