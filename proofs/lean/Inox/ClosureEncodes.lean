/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncodes
import all Inox.Semantics

@[expose] public section


/-!
# The closures of the input relate to closures of the encoded program

`closure_rel`: a closure of the input, of a function `.Lambda ps b` whose body type checks in a context
`ctx`, relates by `Rel`, at the kind of its type, to the closure of the encoded program with the
encoded parameters, what `enc` makes of the body, and environments whose type bindings relate by
`TysAt` and whose values of the variables of the context that the function captures relate at the
kinds of their types.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- Values of the captured variables `Γ0` in two environments, related at their kinds, give the
tuples that `Rel.closure` asks for. -/
theorem caps_tuple {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
    {vars vars' : List Binding} : ∀ (Γ0 : List (Id × Kind)),
    (∀ p ∈ Γ0, ∃ v v', lookup_var vars p.1 = .Ok v ∧ lookup_var vars' p.1 = .Ok v' ∧
      Rel O P N R E T0 S p.2 v v') →
    ∃ vs vs', Rel O P N R E T0 S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs') ∧
      (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok ∧
      (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok
  | [], _ => ⟨[], [], .tupleNil, rfl, rfl⟩
  | p :: Γ0, h => by
    obtain ⟨v, v', hv, hv', hr⟩ := h p (List.mem_cons_self ..)
    obtain ⟨vs, vs', hrs, hvs, hvs'⟩ := caps_tuple Γ0 fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨v :: vs, v' :: vs', .tupleCons hr hrs, by simp [hv, hvs], by simp [hv', hvs']⟩

/-- A closure of a lambda that encodes to `.Lambda ps' body'` (an `Encodes` derivation at any `Te`,
`Γ`, `cl` and `u`) relates to the closure of the encoding, given related type bindings, the typing
of the arguments that `Rel.closure` asks, and values of the captured variables that relate at the
kinds that `Γ` gives them. -/
theorem lambda_closure_rel {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
    {Te : Nat → Ty → Prop} {cl u : Bool} {Γ : Id → Option Kind} {ps ps' : List Param}
    {body body' : Expr} {ks : List Kind} {k : Kind}
    (he : Encodes N S Te cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) u)
    {tys tys' : List TypeBinding} {vars vars' : List Binding} (hTy : TysAt O N S.quant Te T0 tys tys')
    (hArg : S.cmpArgs ks = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps)))) (.tuple ks))
    (hcap : ∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
      ∃ v v', lookup_var vars x = .Ok v ∧ lookup_var vars' x = .Ok v' ∧
        Rel O P N R E T0 S kx v v') :
    Rel O P N R E T0 S (.fn ks k) (.ClosureV ps body (.Env tys vars))
      (.ClosureV ps' body' (.Env tys' vars')) := by
  cases he with
  | primOp hp => cases hp
  | lambda hub hcb Γ0 hΓ hfree _ hp hbody hps hnb _ _ =>
    obtain ⟨vs, vs', hr, hv, hv'⟩ := caps_tuple (vars := vars) (vars' := vars') Γ0 fun p hp' =>
      hcap p.1 p.2 (hΓ p hp') (hfree p hp')
    exact .closure (fun h => hub (.inl h)) (fun h => hcb (.inl h)) Γ0 hp hTy hbody hr hv hv'
      hps hnb hArg

section Main
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef}
  {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality}
  {ft : FunctionTypes} {gt : List Inst} {sub : List Param}

/-- The context of the body of `.Lambda ps b` in the context `ctx`, as `type_of` and `enc` make
it. -/
abbrev bodyCtx (sub : List Param) (ctx ps : List Param) : List Param :=
  append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx

/-- What the encoder makes of a lambda whose body type checks encodes it, also where the lambda itself doesn't type check: a
closure may capture variables that its context has no type of. -/
theorem lambda_encodes (hF : Fit N S Te K cs ss gt sub) {ctx ps : List Param} {b : Expr} {u : Ty}
    (hb : type_of (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b = some u)
    (hg : gapFree N K (.Lambda ps b) = true)
    (hbo : bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b) = true) :
    Encodes N S Te true (ctxKinds K ctx) (.Lambda ps b) (.Lambda (encParams N ps)
        (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b))
      (kindOf K (.FunctionType (erase_all (subst_types sub (param_types ps))) u)) false := by
  have hg' : anyE (gapE K) (nbq N) (.Lambda ps b) = false := by simpa [gapFree] using hg
  have hpk : (param_types ps).all K.paramOk = true := by
    simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg'; exact hg'.1
  have hnb : noBagPs N ps = true := noBagPs_of_any (by
    simp only [anyE, gapE, Bool.or_eq_false_iff] at hg'; exact hg'.2.1)
  have hgb : gapFree N K b = true := by
    simp only [anyE, gapE, Bool.or_eq_false_iff] at hg'; simpa [gapFree] using hg'.2.2
  have hlen := param_tys_length sub ps
  simp only [kindOf]
  refine .lambda (ub := false) (cb := true) (by simp [hF.flatFns]) (fun _ => rfl)
    (capKinds K ctx (fun x => occurs_free x (.Lambda ps b) && occurs_free x (.Lambda (encParams N ps)
      (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b))) ctx)
    ?_ ?_ ?_ (param_ids_encParams N ps).symm ?_ rfl hnb (hF.cmp ps hpk) (hF.lam ps hpk)
  · intro p hp
    obtain ⟨hc, t, ht, hk⟩ := mem_capKinds hp
    rw [hk]; simp [ctxKinds, ht]
  · intro p hp; exact (Bool.and_eq_true _ _ ▸ (mem_capKinds hp).1).1
  · intro p hp; exact (Bool.and_eq_true _ _ ▸ (mem_capKinds hp).1).2
  · refine encLamBody_encodes hF hb hgb (enc_encodes hF hb hgb (by simpa only [bagsOk] using hbo) ?_)
    intro x t hx ht
    dsimp only
    rw [ctx_type_zip x _ _ ctx hlen] at ht
    rw [lookup_zip K x _ _ _ hlen]
    split
    · rename_i hm; simp only [hm, ↓reduceIte] at ht; rw [ht]; rfl
    · rename_i hm; simp only [hm, ↓reduceIte] at ht
      have hx' : occurs_free x (.Lambda (encParams N ps) (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub
          (bodyCtx sub ctx ps) b)) = true := by
        simp only [occurs_free, param_ids_encParams, fv_encLamBody N K _ gt sub hF.closed, Bool.or_eq_true,
          Bool.and_eq_true, Bool.not_eq_true']
        exact .inr ⟨Bool.eq_false_iff.2 (fun h => hm (mem_id_iff.1 h)), hx⟩
      have hlam : enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b) = .Lambda (encParams N ps)
          (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b) := enc_lambda ..
      have hx0 := fv_enc hF.closed _ ctx x (by rw [hlam]; exact hx')
      exact lookup_capKinds (by simp [hx0, hx']) ht (ctx_mem_of_type ht)
/-- A closure of the input relates to the closure of the encoded program with what the encoder
makes of its function, given related type bindings and related values of the variables that the
function captures. -/
theorem closure_rel {O : Oracle} {P : Program} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    (hF : Fit N S Te K cs ss gt sub) {ctx ps : List Param} {b : Expr}
    {u : Ty} (hT : type_of (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b = some u)
    (hg : gapFree N K (.Lambda ps b) = true)
    (hbo : bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b) = true)
    {tys tys' : List TypeBinding}
    {vars vars' : List Binding} (hTy : TysAt O N S.quant Te T0 tys tys')
    (hArg : S.cmpArgs (kindsOf K (erase_all (subst_types sub (param_types ps)))) = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
        (.tuple (kindsOf K (erase_all (subst_types sub (param_types ps))))))
    (hcap : ∀ x t, occurs_free x (.Lambda ps b) = true → ctx_type ctx x = some t →
      ∃ v v', lookup_var vars x = .Ok v ∧ lookup_var vars' x = .Ok v' ∧
        Rel O P N R E T0 S (kindOf K t) v v') :
    Rel O P N R E T0 S (kindOf K (.FunctionType (erase_all (subst_types sub (param_types ps))) u)) (.ClosureV ps b (.Env tys vars))
      (.ClosureV (encParams N ps)
        (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b)
        (.Env tys' vars')) := by
  have he := lambda_encodes hF hT hg hbo
  simp only [kindOf] at he ⊢
  cases he with
  | primOp hp => cases hp
  | lambda hub hcb Γ0 hΓ hfree _ hp hbody hps hnb _ _ =>
    obtain ⟨vs, vs', hr, hv, hv'⟩ := caps_tuple (vars := vars) (vars' := vars') Γ0 fun p hp' => by
      have h1 := hΓ p hp'
      simp only [ctxKinds, Option.map_eq_some_iff] at h1
      obtain ⟨t, ht, hk⟩ := h1
      rw [← hk]; exact hcap _ t (hfree p hp') ht
    exact .closure (fun h => hub (.inl h)) (fun h => hcb (.inl h)) Γ0 hp hTy hbody hr hv hv'
      hps hnb hArg

/-- The values of a list of bindings, as `f` makes them. -/
def encVars (f : Value → Value) : List Binding → List Binding
  | [] => []
  | .Binding x v :: rest => .Binding x (f v) :: encVars f rest

theorem lookup_encVars (f : Value → Value) {x : Id} {v : Value} :
    ∀ {vars : List Binding}, lookup_var vars x = .Ok v → lookup_var (encVars f vars) x = .Ok (f v)
  | [], h => by simp [lookup_var] at h
  | .Binding y w :: rest, h => by
    simp only [lookup_var, encVars] at h ⊢
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceDIte, Result.Ok.injEq] at h ⊢; rw [h]
    · simp only [hxy, ↓reduceDIte] at h ⊢; exact lookup_encVars f h

end Main

end Inox.Encoded
