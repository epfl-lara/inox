/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Extensional
public import Inox.Joined.AdmissibleIff
public import Inox.Joined.ClosedEnv
public import Inox.Joined.SameUpto
public import Inox.Joined.ScopedTyping
public import Inox.MonoAll
public import Inox.Steps.Drop
public import Inox.TypeSubst
public import Inox.TypingClass
public import Inox.Joined.ChainCodes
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

namespace Inox.Joined

open Inox.Semantics Inox.TypeSubst

/-- The lookup of type parameters zipped with the erasures of types agrees, up to erasure, with
the substitution that binds them to the types. -/
theorem zip_erase_lookup (tparams : List Id) (Us : List Ty) (x : Id) :
    ((tparams.zip (erase_all Us)).lookup x).map erase =
      (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams Us []) x).map erase := by
  rw [Inox.TypeSubst.bindS_bind_types_lookup]
  induction tparams generalizing Us with
  | nil => simp
  | cons y ids ih =>
    cases Us with
    | nil => simp [erase_all]
    | cons U Us =>
      simp only [erase_all, List.zip_cons_cons, List.lookup_cons]
      split <;> simp_all [Inox.Semantics.erase_erase]

/-- A type that mentions no variable pairs with itself without pairing variables. -/
theorem pair_closed {n : Nat} {T : Ty} (h : closedIn n [] T = true) :
    pair_type [] [] [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self []) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := []) (tys2 := []) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd (fv_closedIn n [] T h hf.2.2.1) (by simp)

/-- Whether a value of type-checked closures of the erasure of the type is found at a depth of at
most `n`, which Inox needn't give the type: it may not satisfy the invariants and the refinements.
A data value of a sort with an equality of its own is one only where `qe false` says that the
equality evaluates on the fields of its constructor (`EqEv`). -/
def tcvB (cs : List Constructor) (ss : List ADTSort) (qe : Bool → Id → List Ty → List Ty → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
    | .RoundingModeType | .TypeParameter _
    | .SetType _ => true
    | .BagType T => eqTy ss (eqSorts cs ss true) true (erase T)
    | .BVType _ w => decide (0 < w)
    | .FPType e s => fp_format e s
    | .MapType _ V => tcvB cs ss qe n V
    | .TupleType Ts => Ts.all (tcvB cs ss qe n)
    | .FunctionType _ U => declared_type ss (erase U) && tcvB cs ss qe n U
    | .RefinementType _ U _ => tcvB cs ss qe n U
    | .ADTType s args => cs.any fun
      | .Constructor c _ _ => match ctorTys cs ss s (erase_all args) c with
        | some Fs => (!sortEq ss s || qe false s (erase_all args) Fs) && Fs.all (tcvB cs ss qe n)
        | none => false
    | _ => false

/-- What `inhabitedR` asks of the values of a sort `s` with an equality of its own, at the type
arguments `tps`, of the constructor whose fields are of the types `Fs`: the equality evaluates on
the fields (`EqEv`), and, if `r`, the values of the sort are the same as themselves. -/
def QeOk (O : Oracle) (P : Program) (r : Bool) (s : Id) (tps Fs : List Ty) : Prop :=
  EqEv P s tps Fs ∧ (r = true → ∀ args c xs, erase_all args = tps → sortEq (pSs P) s = true →
    ctorTys (pCs P) (pSs P) s tps c = some Fs →
    (∀ E, O.DetC QEquiv.SQ (.has_type P (.Env [] E) (.ADTV c tps xs) (.ADTType s args)) true) →
      SelfSame O P (.ADTV c tps xs))

/-- No sort with an equality of its own is taken to have one that evaluates. -/
def noQe : Bool → Id → List Ty → List Ty → Bool := fun _ _ _ _ => false

theorem noQe_ok {O : Oracle} {P : Program} : ∀ r s tps Fs, noQe r s tps Fs = true → QeOk O P r s tps Fs :=
  fun _ _ _ _ h => by cases h

/-- Whether a value of the type is found at a depth of at most `n`: a data value is one of a
constructor whose fields have values of their types, of a sort without invariant, and without an
equality of its own unless `qe r` accepts it (`QeOk`). If `r`, the value is the same as itself. The value has no
part of a type of data of `seen`, those around it: the smallest one doesn't. If `pt`, functions are
partial, and a function type has the values that return on no argument, of a value of `tcvB` with
`qe`. It is a function value only if `nf`, where the oracle admits these. -/
def inhabitedR (nf pt : Bool) (cs : List Constructor) (ss : List ADTSort) (qe : Bool → Id → List Ty → List Ty → Bool) : Nat → List Ty → Bool → Ty → Bool
  | 0, _, _, _ => false
  | n + 1, seen, r, T => match T with
    | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
    | .RoundingModeType | .TypeParameter _
    | .SetType _ => true
    | .BagType T => eqTy ss (eqSorts cs ss true) true (erase T)
    | .BVType _ w => decide (0 < w)
    | .FPType e s => fp_format e s
    | .MapType _ V => inhabitedR nf pt cs ss qe n seen r V
    | .TupleType Ts => Ts.all (inhabitedR nf pt cs ss qe n seen r)
    | .FunctionType _ U => nf && (Inox.Lowered.tyEq 0 (erase U) U && declared_type ss U &&
      inhabitedR nf pt cs ss qe n seen true U || pt && (declared_type ss (erase U) && tcvB cs ss qe n U))
    | .ADTType s args => !seen.any (Inox.Lowered.tyEq 100 (.ADTType s args)) && args.all (closedIn 1000 []) &&
      match lookup_sort ss s with
      | .Ok (.Sort _ tparams none eq) => tparams.length == args.length &&
        cs.any fun
          | .Constructor c _ _ =>
            (eq.isNone || (ctorTys cs ss s (erase_all args) c).any (qe r s (erase_all args))) &&
            match lookup_ctor cs c with
            | .Ok (.Constructor _ s' fs) => s' == s && fs.all fun
              | .Param _ F => inhabitedR nf pt cs ss qe n (.ADTType s args :: seen) r
                  (dsubst (bindS noS (bind_types tparams args [])) F)
            | _ => false
      | _ => false
    | _ => false

/-- Whether a value of the type is found at a depth of at most `n`. -/
def inhabited (pt : Bool) (cs : List Constructor) (ss : List ADTSort) (n : Nat) (T : Ty) : Bool :=
  inhabitedR true pt cs ss noQe n [] false T

/-- The variable that the lambda of a constant function captures. -/
def constVar : Id := "$c"

/-- The parameters of the lambda of a constant function. -/
def constParams (Ts : List Ty) : List Param := Ts.map (.Param "$x")

/-- The value of a lambda of the parameter types `Ts` that returns `v`. -/
def constV (Ts : List Ty) (v : Value) : Value :=
  .ClosureV (constParams Ts) (.Variable constVar) (.Env [] [.Binding constVar v])

theorem param_types_const : ∀ Ts : List Ty, param_types (constParams Ts) = Ts
  | [] => rfl
  | T :: Ts => by
    have := param_types_const Ts
    simp only [constParams, List.map_cons, param_types] at this ⊢; rw [this]

theorem const_id_free (Ts : List Ty) : mem_id constVar (param_ids (constParams Ts)) = false := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih =>
    simp only [constParams, List.map_cons, param_ids, mem_id] at ih ⊢
    rw [Bool.or_eq_false_iff]; exact ⟨by simp [constVar], ih⟩

theorem bind_all_skip {x : Id} {v : Value} : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    mem_id x ids = false → bind_all ids vs = .Ok bs →
      lookup_var (append_env bs [.Binding x v]) x = .Ok v
  | [], [], bs, _, h => by
    simp only [bind_all, Result.Ok.injEq] at h; subst h; simp [append_env, lookup_var]
  | [], _ :: _, _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, _, h => by simp [bind_all] at h
  | y :: ids, w :: vs, bs, hx, h => by
    simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      simp only [Result.Ok.injEq] at h
      subst h
      simp only [append_env, lookup_var]
      rw [dite_eq_right hx.1]
      exact bind_all_skip hx.2 hbs
    · cases h
    · cases h

variable {O : Oracle} {P : Program}

/-- A constant function has no other result than its constant. -/
theorem apply_constV {qa : Question → Bool} {fuel : Int} {Ts : List Ty} {v r : Value}
    {vs : List Value} (h : apply_with O qa P true fuel (constV Ts v) vs = .Ok r) : r = v := by
  simp only [constV, apply_with] at h
  split at h
  · cases h
  · split at h
    · next bs hbs =>
      simp only [eval_with, env_vars] at h
      rw [bind_all_skip (const_id_free Ts) hbs] at h
      exact (Result.Ok.inj h).symm
    · cases h
    · cases h

theorem bind_all_args : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ids.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [bind_all] at h
  | _ :: _, _ :: _, _, h => by
    rw [bind_all] at h
    split at h
    · next hbs => simp [bind_all_args hbs]
    · cases h
    · cases h

theorem constParams_length (Ts : List Ty) : (constParams Ts).length = Ts.length := by
  simp [constParams]

/-- A constant function has a result on all arguments of its types. -/
theorem constV_terminates (Ts : List Ty) (v : Value) (env : Env) :
    O.Det (.function_terminates P env (constV Ts v) Ts) true := by
  apply Oracle.Det.step; intro qa hqa
  simp only [Oracle.rhsWith]
  split
  · rfl
  · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    intro vs
    by_cases hl : vs.length = Ts.length
    · obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids (constParams Ts)) vs
        (by rw [Inox.Typing.param_ids_length', constParams_length]; exact hl)
      refine .inr ⟨1, v, ?_⟩
      simp only [constV, apply_with, hbs]
      simp [eval_with, env_vars, bind_all_skip (const_id_free Ts) hbs]
    · exact .inl (hqa _ _ (Inox.Typing.have_types_len_det vs Ts hl))

/-- The value of a lambda of the parameter types `Ts` that captures `v` and returns on no argument. -/
def neverV (Ts : List Ty) (v : Value) : Value :=
  .ClosureV (constParams Ts) (.Assume (.BooleanLiteral false) (.Variable constVar))
    (.Env [] [.Binding constVar v])

/-- The oracle admits in `P` the constant functions that are admissible, and the functions that return
on no argument, of values that assume nothing. An oracle that admits every closure does. -/
structure _root_.Inox.Semantics.Oracle.AdmitsConsts (O : Oracle) (P : Program) : Prop where
  const : ∀ Ts U v, noAsmV (safeAll P) v = true →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (constV Ts v) = true →
    admitted O P (.FunctionType Ts U) (constV Ts v) = true
  never : ∀ Ts U v, noAsmV (safeAll P) v = true →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (neverV Ts v) = true →
    admitted O P (.FunctionType Ts U) (neverV Ts v) = true

/-- A function that captures a value that the semantics admits, and whose body of its type reads only
this value, is one that it admits if the oracle does. -/
theorem tcad_captured (hO : O.Sound) (hR : DistinctEv O P) {Ts : List Ty} {U : Ty} {v : Value}
    {b : Expr} (hb : ∀ Γ : List (Id × Ty), ibVarTy Γ constVar = some U →
      tcE (pCs P) (pSs P) [] [] Γ b = some (erase U))
    (hp : pure_expr (pSs P) b = true) (hf : ∀ x, occurs_free x b = true → x = constVar)
    (hC : admissible O P (O.lambdas P) (.FunctionType Ts U)
        (.ClosureV (constParams Ts) b (.Env [] [.Binding constVar v])) = true →
      admitted O P (.FunctionType Ts U)
        (.ClosureV (constParams Ts) b (.Env [] [.Binding constVar v])) = true ∨
      O.Opaque P (erase_all Ts) (erase U) (.ClosureV (constParams Ts) b (.Env [] [.Binding constVar v])))
    (hU : declared_type (pSs P) (erase U) = true) (h : TCV O P (erase U) v) :
    TCV O P (.FunctionType (erase_all Ts) (erase U))
      (.ClosureV (constParams Ts) b (.Env [] [.Binding constVar v])) := by
  have hps : erase_all ((param_types (constParams Ts)).map (esubst fun x => List.lookup x [])) =
      erase_all Ts := by
    rw [param_types_const]
    clear hC
    induction Ts with
    | nil => rfl
    | cons T Ts ih => simp only [List.map_cons, erase_all, ih, esubst_nil, erase_erase]
  have hz : ∀ (ids : List Id) (Us : List Ty), mem_id constVar ids = false →
      ibVarTy (ids.zip Us ++ [(constVar, U)]) constVar = some U := by
    intro ids
    induction ids with
    | nil => intro Us _; simp [ibVarTy]
    | cons y ids ih =>
      intro Us hm
      simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
      cases Us with
      | nil => simp [ibVarTy]
      | cons V Us =>
        simp only [List.zip_cons_cons, List.cons_append, ibVarTy]
        rw [ite_eq_right hm.1]; exact ih Us hm.2
  have hb' : tcE (pCs P) (pSs P) [] [] ((param_ids (constParams Ts)).zip (erase_all
      ((param_types (constParams Ts)).map (esubst fun x => List.lookup x []))) ++ [(constVar, U)])
      b = some (erase U) := hb _ (hz _ _ (const_id_free Ts))
  have hbd : CtxBound [(constVar, U)] [.Binding constVar v] (.Lambda (constParams Ts) b) :=
    fun x _ => by by_cases hx : x = constVar <;> simp [ibVarTy, lookup_var, hx]
  have hval : CtxVA (.admitted O P) P [(constVar, U)] [.Binding constVar v] := fun x T a hT ha => by
    by_cases hx : x = constVar
    · subst hx
      simp only [ibVarTy, ↓reduceIte, Option.some.injEq] at hT
      simp only [lookup_var, ↓reduceDIte, Result.Ok.injEq] at ha
      subst hT; subst ha; exact h
    · simp [ibVarTy, hx] at hT
  have he : erase (.FunctionType (erase_all ((param_types (constParams Ts)).map (esubst fun x =>
      List.lookup x []))) (erase (erase U))) = erase (.FunctionType Ts U) := by
    simp only [erase, hps, erase_erase, erase_all_erase_all]
  have ha := admissible_of_clo hR hO.toSoundRest gtOk_nil hb' tyAgree_nil
    hp (reads_declared_iff.mpr fun x t hm hx => by
      cases hf x hx
      obtain ⟨T, -, he⟩ := List.mem_map.mp hm
      exact absurd (Param.Param.inj he).1 (by decide)) hbd (fun x T hT _ => by
      simp only [ibVarTy] at hT
      split at hT <;> cases hT
      exact hU) hval
  have ha : admissible O P (O.lambdas P) (.FunctionType Ts U)
      (.ClosureV (constParams Ts) b (.Env [] [.Binding constVar v])) = true := by
    unfold admissible at ha ⊢; rw [← he]; exact ha
  have hA : CloAsk (.admitted O P) (erase_all ((param_types (constParams Ts)).map
      (esubst fun x => List.lookup x []))) (erase (erase U))
      (.ClosureV (constParams Ts) b (.Env [] [.Binding constVar v])) := by
    rw [hps, erase_erase]
    exact (hC ha).imp
      (fun h => (admitted_erase (by simp only [erase, erase_erase, erase_all_erase_all])).trans h)
      fun ho => opaqueAsk_opaqueTy.2
        ⟨(Inox.QEquiv.admissible_erase (by simp only [erase, erase_erase, erase_all_erase_all])).trans ha, ho⟩
  have := TCVA.clo (hA := ⟨hA⟩) [] gtOk_nil [] [(constVar, U)] hb' hbd hval tyAgree_nil
  rwa [hps, erase_erase] at this

/-- A constant function of a value that the semantics admits is one that it admits. -/
theorem tcad_constV (hO : O.Sound) (hR : DistinctEv O P)
    (hC : O.AdmitsConsts P) {Ts : List Ty} {U : Ty} {v : Value} (hv : noAsmV (safeAll P) v = true)
    (hU : declared_type (pSs P) (erase U) = true) (h : TCV O P (erase U) v) :
    TCV O P (.FunctionType (erase_all Ts) (erase U)) (constV Ts v) :=
  tcad_captured hO hR (fun Γ h => by simp only [tcE]; rw [h]; rfl) (by simp [pure_expr])
    (fun x hx => by simpa only [occurs_free, decide_eq_true_eq] using hx) (fun h => .inl (hC.const _ _ _ hv h)) hU h

/-- A function of `neverV` that captures a value that the semantics admits is one that it admits. -/
theorem tcad_neverV (hO : O.Sound) (hR : DistinctEv O P)
    (hC : O.AdmitsConsts P) {Ts : List Ty} {U : Ty} {v : Value} (hv : noAsmV (safeAll P) v = true)
    (hU : declared_type (pSs P) (erase U) = true) (h : TCV O P (erase U) v) :
    TCV O P (.FunctionType (erase_all Ts) (erase U)) (neverV Ts v) :=
  tcad_captured hO hR (fun Γ h => by simp only [tcE, isTy]; rw [h]; rfl) (by simp [pure_expr])
    (fun x hx => by
      simpa only [occurs_free, Bool.false_or, decide_eq_true_eq] using hx) (fun h => .inl (hC.never _ _ _ hv h)) hU h

theorem apply_neverV {qa : Question → Bool} {fuel : Int} {Ts : List Ty} {v r : Value}
    {vs : List Value} : apply_with O qa P true fuel (neverV Ts v) vs ≠ .Ok r := by
  intro h
  simp only [neverV, apply_with] at h
  split at h
  · cases h
  · split at h
    · simp [eval_with, eval_bool_with] at h
    · cases h
    · cases h

/-- `v` is a value that the semantics admits at the type `T`, and Inox gives it the type in every
environment of variables. -/
def Inhab (O : Oracle) (P : Program) (T : Ty) (v : Value) : Prop :=
  TCV O P (erase T) v ∧ ∀ E, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true

/-- A constant function captures only its constant. -/
theorem noAsmV_constV {S : Safe} {Ts : List Ty} {v : Value} (h : noAsmV S v = true) :
    noAsmV S (constV Ts v) = true := by
  simp [constV, noAsmV, noAsm, noAsmFree, h]

/-- A function that returns on no argument captures only a value. -/
theorem noAsmV_neverV {S : Safe} {Ts : List Ty} {v : Value} (h : noAsmV S v = true) :
    noAsmV S (neverV Ts v) = true := by
  simp [neverV, noAsmV, noAsm, noAsmFree, h]

/-- `Inhab`, where, if `r`, the value is the same as itself, and the oracle needs to admit it. -/
def InhabR (O : Oracle) (P : Program) (r : Bool) (T : Ty) (v : Value) : Prop :=
  Inhab O P T v ∧ (r = true → SelfSame O P v) ∧ noAsmV (safeAll P) v = true

theorem inhab_of_det (hTW : O.Answered) {r : Bool} {T : Ty} {v : Value}
    (h : TCV O P (erase T) v) (hs : SelfSame O P v)
    (ht : ∀ E, O.Det (.has_type P (.Env [] E) v T) true) (ha : noAsmV (safeAll P) v = true) :
    ∃ v, InhabR O P r T v :=
  ⟨v, ⟨h, fun _ => hTW.detC_of_det (ht _)⟩, fun _ => hs, ha⟩

/-- A constant function has at lists of arguments of one length either no value or its constant. -/
theorem constV_both (hA : ApplyMono O P) (Ts : List Ty) (v : Value) {vs ws : List Value}
    (hl : vs.length = ws.length) :
    (∀ m x, apply O P true m (constV Ts v) vs ≠ .Ok x ∧ apply O P true m (constV Ts v) ws ≠ .Ok x) ∨
      ∃ m, apply O P true m (constV Ts v) vs = .Ok v ∧ apply O P true m (constV Ts v) ws = .Ok v := by
  have hr : ∀ {m vs x}, apply O P true m (constV Ts v) vs = .Ok x → x = v := fun h =>
    apply_constV (qa := O.answer) (by rw [apply_with_answer']; exact h)
  have ht : ∀ {vs ws : List Value} {m x}, vs.length = ws.length →
      apply O P true m (constV Ts v) vs = .Ok x →
      ∃ m, apply O P true m (constV Ts v) ws = .Ok v := fun {vs ws m x} hl h => by
    rw [constV, apply.eq_def] at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · next bs hbs =>
      obtain ⟨bs', hbs'⟩ := Inox.Typing.bind_all_of_length (param_ids (constParams Ts)) ws
        (by rw [← hl]; exact (bind_all_args hbs).symm)
      refine ⟨1, ?_⟩
      simp only [constV, apply, hbs']
      simp [eval, env_vars, bind_all_skip (const_id_free Ts) hbs']
    · cases h
    · cases h
  by_cases h : ∃ m x, apply O P true m (constV Ts v) vs = .Ok x
  · obtain ⟨m, x, h⟩ := h
    obtain ⟨m1, h1⟩ := ht hl h
    obtain ⟨m2, h2⟩ := ht hl.symm h1
    exact .inr ⟨max m1 m2, hA _ _ (by omega) _ _ _ h2,
      hA _ _ (by omega) _ _ _ h1⟩
  · exact .inl fun m x => ⟨fun h1 => h ⟨m, x, h1⟩, fun h1 => h ⟨_, _, (ht hl.symm h1).choose_spec⟩⟩

/-- A constant function whose constant is the same as itself is congruent, and the same as itself. -/
theorem constV_congruent (hO : O.Sound) (hTW : O.Answered) (Ts : List Ty) {v : Value}
    (hv : SelfSame O P v) :
    O.congruent P (constV Ts v) = true ∧ SelfSame O P (constV Ts v) := by
  constructor
  · refine congruent_of_takesSame hTW fun qa hqa vs ws _ _ h => ?_
    rcases constV_both (applyMono_withAnswers hO qa) Ts v (h 1 (by omega)).length_eq with
      h | ⟨m, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨m, v, v, h1, h2, hv qa hqa⟩
  · intro qa hqa n
    have hS := sameUpto_sameR (P := P) (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    by_cases hn : 0 < n
    · refine (hS.clo hn).2 ⟨⟨_, _, _, rfl⟩, fun vs _ => ?_⟩
      rcases constV_both (applyMono_withAnswers hO qa) Ts v (vs := vs) (ws := vs) rfl with
        h | ⟨m, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨m, v, v, h1, h2, hv qa hqa _⟩
    · exact hS.zero (by omega)

/-- A function that returns on no argument is congruent, and the same as itself. -/
theorem neverV_congruent (hO : O.Sound) (hTW : O.Answered) (Ts : List Ty) (v : Value) :
    O.congruent P (neverV Ts v) = true ∧ SelfSame O P (neverV Ts v) := by
  have hno : ∀ (O : Oracle) vs m x, apply O P true m (neverV Ts v) vs ≠ .Ok x := fun O vs m x h =>
    apply_neverV (qa := O.answer) (by rw [apply_with_answer']; exact h)
  constructor
  · exact congruent_of_takesSame hTW fun qa hqa vs ws _ _ h =>
      .inl fun m x => ⟨hno _ _ m x, hno _ _ m x⟩
  · intro qa hqa n
    have hS := sameUpto_sameR (P := P) (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    by_cases hn : 0 < n
    · exact (hS.clo hn).2 ⟨⟨_, _, _, rfl⟩, fun vs _ => .inl fun m x => ⟨hno _ _ m x, hno _ _ m x⟩⟩
    · exact hS.zero (by omega)

theorem tcvB_list {f : Ty → Bool} (ih : ∀ T, f T = true → ∃ v, TCV O P (erase T) v ∧ noAsmV (safeAll P) v = true) :
    ∀ Ts : List Ty, Ts.all f = true → ∃ vs, TCVL O P (erase_all Ts) vs ∧
      noAsmVs (safeAll P) vs = true
  | [], _ => ⟨[], .nil, by simp [noAsmVs]⟩
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, h1, a1⟩ := ih T h.1
    obtain ⟨vs, h2, a2⟩ := tcvB_list ih Ts h.2
    exact ⟨v :: vs, .cons h1 h2, by simp only [noAsmVs, a1, a2, Bool.and_self]⟩

/-- The erasure of a type of `tcvB` has a value of type-checked closures, which assume nothing. -/
theorem tcvB_typed (hO : O.Sound) (hR : DistinctEv O P) (hC : O.AdmitsConsts P)
    {qe : Bool → Id → List Ty → List Ty → Bool} (hqe : ∀ s tps Fs, qe false s tps Fs = true → EqEv P s tps Fs) :
    ∀ (n : Nat) (T : Ty), tcvB (pCs P) (pSs P) qe n T = true →
    ∃ v, TCV O P (erase T) v ∧ noAsmV (safeAll P) v = true
  | 0, _, h => by simp [tcvB] at h
  | n + 1, T, h => by
    have ih := tcvB_typed hO hR hC hqe n
    unfold tcvB at h
    split at h
    · exact ⟨.IntV 0, .base rfl, by simp [noAsmV]⟩
    · exact ⟨.BoolV false, .base rfl, by simp [noAsmV]⟩
    · exact ⟨.UnitV, .base rfl, by simp [noAsmV]⟩
    · exact ⟨.CharV 0, .base (by simp [erase, baseV, value_in_range]), by simp [noAsmV]⟩
    · exact ⟨.RealV 0 1, .base (by
        have ha : Inox.Semantics.abs (0 : Int) = 0 := by decide
        have hg1 : gcd (1 : Int) 0 = 1 := by unfold gcd; simp
        have hg : gcd (0 : Int) 1 = 1 := by unfold gcd; simp [hg1]
        simp only [erase, baseV, value_in_range, ha, hg]; decide), by simp [noAsmV]⟩
    · exact ⟨.StringV [], .base (by simp [erase, baseV, value_in_range, valid_chars]), by simp [noAsmV]⟩
    · exact ⟨.RoundingModeV .RNE, .base rfl, by simp [noAsmV]⟩
    · next a => exact ⟨.GenericV a 0, .base (by simp [erase, baseV]), by simp [noAsmV]⟩
    · next U => exact ⟨.SetV U [], .set (hA := ⟨0, by simp [distinct_values]⟩) .nil
        (by simp [storedOk, prims_distinct, erase_erase]),
        by simp [noAsmV, noAsmVs]⟩
    · next U => exact ⟨.BagV U [], .bag (hA := ⟨by rwa [erase_erase],
        fun _ _ h => by simp at h, 0, by simp [bag_elems, distinct_values]⟩) .nil (erase_erase U).symm, by simp [noAsmV, noAsmBag]⟩
    · next s w =>
      exact ⟨.BVV s w 0, .base (by
        simp [erase, baseV, value_in_range, Inox.Steps.Drop.pow2_pos, of_decide_eq_true h]),
        by simp [noAsmV]⟩
    · next e m =>
      exact ⟨.FPV e m 0, .base (by
        simp [erase, baseV, value_in_range, fp_bits_ok, h, fp_canonical, fp_nan, fp_frac,
          Inox.Steps.Drop.pow2_pos]), by simp [noAsmV]⟩
    · next K V =>
      obtain ⟨d, h1, a1⟩ := ih V h
      exact ⟨.MapV K V [] d, .map (hA := ⟨0, by simp [map_keys, distinct_values]⟩) .nil h1
        ⟨by simp [storedOk, map_keys, prims_distinct, erase_erase], (erase_erase V).symm⟩,
        by simp only [noAsmV, noAsmMap, a1, Bool.and_self]⟩
    · next Ts =>
      obtain ⟨vs, h1, a1⟩ := tcvB_list ih Ts h
      exact ⟨.TupleV vs, .tuple h1, by simp only [noAsmV, a1]⟩
    · next Ts U =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨v, h1, a1⟩ := ih U h.2
      exact ⟨neverV Ts v, tcad_neverV hO hR hC a1 h.1 h1, noAsmV_neverV a1⟩
    · next U _ => exact ih U h
    · next s args =>
      obtain ⟨⟨c, s1, fs1⟩, -, hf⟩ := List.any_eq_true.mp h
      dsimp only at hf
      split at hf
      · next Fs hF =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hf
        obtain ⟨vs, h1, a1⟩ := tcvB_list ih Fs hf.2
        exact ⟨.ADTV c (erase_all args) vs, .adt hF h1 (fun hq => hf.1.elim
          (fun h0 => by rw [h0] at hq; cases hq) (hqe _ _ _)) rfl, by simp only [noAsmV, a1]⟩
      · cases hf
    · cases h

theorem inhab_list (hTW : O.Answered) {r : Bool} {f : Ty → Bool}
    (ih : ∀ T, f T = true → ∃ v, InhabR O P r T v) :
    ∀ Ts : List Ty, Ts.all f = true → ∃ vs, TCVLA (.admitted O P) P (erase_all Ts) vs ∧
      (∀ E, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs Ts) true) ∧
      (r = true → ∀ qa, O.ConsistentC qa → ∀ n, List.Forall₂ (sameR (O.withAnswers qa) P n) vs vs) ∧
      noAsmVs (safeAll P) vs = true
  | [], _ => ⟨[], .nil, fun E => hTW.step fun _ _ => by simp only [Oracle.rhsWith],
      fun _ _ _ _ => .nil, by simp [noAsmVs]⟩
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, ⟨h1, h2⟩, s1, a1⟩ := ih T h.1
    obtain ⟨vs, h3, h4, s2, a2⟩ := inhab_list hTW ih Ts h.2
    exact ⟨v :: vs, .cons h1 h3, fun E => hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ (h2 E), hqa.2 _ _ (h4 E), Bool.and_self],
      fun hr qa hq n => .cons (s1 hr qa hq n) (s2 hr qa hq n), by simp only [noAsmVs, a1, a2, Bool.and_self]⟩

/-- Values of the types of the fields `fs`, where `tys` binds their type parameters as `σ` does. -/
theorem inhab_fields (hTW : O.Answered) {r : Bool} {f : Ty → Bool}
    (ih : ∀ T, f T = true → ∃ v, InhabR O P r T v) {σ σ' : Id → Option Ty} {tys : List TypeBinding}
    (hE : ERc σ tys) (hσ : ∀ x, (σ' x).map erase = (σ x).map erase) :
    ∀ fs : List Param, (fs.all fun | .Param _ F => f (dsubst σ F)) = true →
      ∃ vs, TCVLA (.admitted O P) P (erase_all ((param_types fs).map (esubst σ'))) vs ∧
        (∀ w, O.DetC QEquiv.SQ (.params_have_types P (.Env tys w) vs fs) true) ∧
        (r = true → ∀ qa, O.ConsistentC qa → ∀ n, List.Forall₂ (sameR (O.withAnswers qa) P n) vs vs) ∧
        noAsmVs (safeAll P) vs = true
  | [], _ => ⟨[], .nil, fun w => hTW.step fun _ _ => by simp only [Oracle.rhsWith],
      fun _ _ _ _ => .nil, by simp [noAsmVs]⟩
  | .Param x F :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, ⟨h1, h2⟩, s1, a1⟩ := ih _ h.1
    obtain ⟨vs, h3, h4, s2, a2⟩ := inhab_fields hTW ih hE hσ fs h.2
    refine ⟨v :: vs, .cons ?_ h3, fun w => ?_, fun hr qa hq n => .cons (s1 hr qa hq n) (s2 hr qa hq n),
      by simp only [noAsmVs, a1, a2, Bool.and_self]⟩
    · show TCV O P (erase (esubst σ' F)) v
      rw [esubst, erase_tsubst_dsubst hσ]; exact h1
    · have ht : O.DetC QEquiv.SQ (.has_type P (.Env tys w) v F) true :=
        hTW.true_detC _ (by simp [Question.IsExt])
          ((has_type_dsubst hTW hE w v F).trans (hTW.detC _ _ (h2 w)))
      exact hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ ht, hqa.2 _ _ (h4 _), Bool.and_self]

theorem _root_.Inox.Semantics.Oracle.TypingWF.admitsConsts {P' : Program} (hT : O.TypingWF P') (hN : O.NoOpaque P') :
    O.AdmitsConsts P' where
  const _ _ _ hv h := by
    simp only [constV] at h ⊢; rw [hT.admitted hN _ _ _ _ (.inr (.inr (noAsmV_constV hv)))]; exact h
  never _ _ _ hv h := by
    simp only [neverV] at h ⊢; rw [hT.admitted hN _ _ _ _ (.inr (.inr (noAsmV_neverV hv)))]; exact h

open Classical in
/-- A constant function is of the types of functions whose results are of a type without refinements of
which its constant is a value that is the same as itself. -/
theorem inhabR_constV (hO : O.Sound) (hTW : O.Answered) (hC : O.AdmitsConsts P) {r : Bool} (Ts : List Ty)
    {U : Ty} {v : Value} (hU : erase U = U) (hd : declared_type (pSs P) U = true) (hv : InhabR O P true U v) : InhabR O P r (.FunctionType Ts U) (constV Ts v) := by
  obtain ⟨⟨h1, h2⟩, hs, ha⟩ := hv
  obtain ⟨hcg, hss⟩ := constV_congruent hO hTW Ts (hs rfl)
  have hcg := hTW.true_detC (.congruent P (constV Ts v)) (by simp [Question.IsExt]) hcg
  have hR : DistinctEv O P := distinctEv_of_respecting hO.toSoundRest hTW.respecting
  have ht := tcad_constV hO hR hC (Ts := Ts) ha (by rw [hU]; exact hd) h1
  have hac : noAsmV (safeAll P) (constV Ts v) = true := noAsmV_constV ha
  refine ⟨⟨ht, fun E => ?_⟩, fun _ => hss, hac⟩
  have hf : O.DetC QEquiv.SQ (.function_has_type P (.Env [] E) (constV Ts v) Ts U) true :=
    hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs fuel r
      by_cases ha : apply_with O qa P true fuel (constV Ts v) vs = .Ok r
      · obtain rfl := apply_constV ha
        simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hU, hqa.2 _ _ (h2 E),
          Bool.or_true, Bool.and_self]
      · simp [ha]
  have hadm : admitted O P (.FunctionType Ts U) (constV Ts v) = true :=
    hC.const _ _ _ ha (admissible_of_tcv (by simp only [erase]) ht)
  exact hTW.step fun qa hqa => by
    have h3 := hqa.2 _ _ hf
    have h4 := hqa.2 _ _ (hTW.detC_of_det (constV_terminates (O := O) (P := P) Ts v (.Env [] E)))
    have h5 := hqa.2 _ _ hcg
    simp only [constV] at h3 h4 h5 hadm ⊢
    simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, hadm,
      param_types_const, h3, h4, h5, decide_true, Bool.and_self]

open Classical in
/-- A type of `inhabitedR` has a value, which is the same as itself if `r`. -/
theorem inhabitedR_typed (hO : O.Sound) (hTW : O.Answered) {nf pt : Bool} (hC : nf = true → O.AdmitsConsts P)
    (hP : pt = true → partialFns P = true) {qe : Bool → Id → List Ty → List Ty → Bool}
    (hqe : ∀ r s tps Fs, qe r s tps Fs = true → QeOk O P r s tps Fs) :
    ∀ (n : Nat) (seen : List Ty) (r : Bool) (T : Ty), inhabitedR nf pt (pCs P) (pSs P) qe n seen r T = true →
      ∃ v, InhabR O P r T v
  | 0, _, _, _, h => by simp [inhabitedR] at h
  | n + 1, seen, r, T, h => by
    have ih := fun {seen : List Ty} => inhabitedR_typed hO hTW hC hP hqe n seen
    have hR : DistinctEv O P := distinctEv_of_respecting hO.toSoundRest hTW.respecting
    have scalar : ∀ v, baseV (erase T) v = true →
        (∀ E, O.Det (.has_type P (.Env [] E) v T) true) → noAsmV (safeAll P) v = true →
          ∃ v, InhabR O P r T v :=
      fun v hb ht ha => inhab_of_det hTW (.base hb) (fun qa _ _ =>
        sameR_base (Oracle.soundRest_withAnswers hO.toSoundRest qa) hb) ht ha
    unfold inhabitedR at h
    split at h
    · exact scalar (.IntV 0) rfl (fun _ => Oracle.Det.int) (by simp [noAsmV])
    · exact scalar (.BoolV false) rfl (fun _ => Oracle.Det.bool) (by simp [noAsmV])
    · exact scalar .UnitV rfl (fun _ => Oracle.Det.leaf fun _ _ => rfl) (by simp [noAsmV])
    · exact scalar (.CharV 0) (by simp [erase, baseV, value_in_range]) (fun _ =>
        Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]) (by simp [noAsmV])
    · exact scalar (.RealV 0 1) (by
        have ha : Inox.Semantics.abs (0 : Int) = 0 := by decide
        have hg1 : gcd (1 : Int) 0 = 1 := by unfold gcd; simp
        have hg : gcd (0 : Int) 1 = 1 := by unfold gcd; simp [hg1]
        simp only [erase, baseV, value_in_range, ha, hg]; decide) (fun _ => Inox.Steps.Drop.real_typed hO _) (by simp [noAsmV])
    · exact scalar (.StringV []) (by simp [erase, baseV, value_in_range, valid_chars]) (fun _ =>
        Oracle.Det.leaf fun _ _ => rfl) (by simp [noAsmV])
    · exact scalar (.RoundingModeV .RNE) rfl (fun _ => Oracle.Det.leaf fun _ _ => rfl) (by simp [noAsmV])
    · next a =>
      exact scalar (.GenericV a 0) (by simp [erase, baseV]) (fun _ =>
        Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, env_types, lookup_type]) (by simp [noAsmV])
    · next U =>
      refine inhab_of_det hTW (v := .SetV U []) (.set (hA := ⟨0, by simp [distinct_values]⟩) .nil ?_) (fun _ _ _ => sameR_set_nil) (fun E => ?_)
        (by simp [noAsmV, noAsmVs])
      · simp [storedOk, prims_distinct, erase_erase]
      · have := Inox.Steps.Drop.set_typed (P := P) hO U (.Env [] E)
        rwa [env_types, Inox.Bridge.resolve_empty hO] at this
    · next U =>
      refine inhab_of_det hTW (v := .BagV U []) (.bag (hA := ⟨by rwa [erase_erase], fun _ _ h => by simp at h, 0, by simp [bag_elems, distinct_values]⟩) .nil (erase_erase U).symm) (fun _ _ _ => sameR_bag_nil)
        (fun E => ?_) (by simp [noAsmV, noAsmBag])
      have := Inox.Steps.Drop.bag_typed (P := P) hO U (.Env [] E)
      rwa [env_types, Inox.Bridge.resolve_empty hO] at this
    · next s w =>
      exact scalar (.BVV s w 0) (by simp [erase, baseV, value_in_range, Inox.Steps.Drop.pow2_pos, of_decide_eq_true h])
        (fun _ => Inox.Steps.Drop.bv_typed hO s w _) (by simp [noAsmV])
    · next e m =>
      exact scalar (.FPV e m 0) (by
        simp [erase, baseV, value_in_range, fp_bits_ok, h, fp_canonical, fp_nan, fp_frac,
          Inox.Steps.Drop.pow2_pos])
        (fun _ => Inox.Steps.Drop.fp_typed hO e m _) (by simp [noAsmV])
    · next K V =>
      obtain ⟨d, ⟨h1, h2⟩, hs, ha⟩ := ih r V h
      refine ⟨.MapV K V [] d, ⟨.map (hA := ⟨0, by simp [map_keys, distinct_values]⟩) .nil h1 ⟨?_, (erase_erase V).symm⟩, fun E => ?_⟩,
        fun hr qa hq n => sameR_map_nil (hs hr qa hq n), by simp only [noAsmV, noAsmMap, ha, Bool.and_self]⟩
      · simp [storedOk, map_keys, prims_distinct, erase_erase]
      · have h0 : O.DetC QEquiv.SQ (.map_has_type P (.Env [] E) [] K V) true :=
          hTW.step fun _ _ => by simp only [Oracle.rhsWith]
        have hdis : ∃ fuel : Int,
            decide (distinct_values O P fuel (map_keys []) = .Ok true) = true :=
          ⟨0, by simp [map_keys, distinct_values]⟩
        exact hTW.step fun qa hqa => by
          simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, hqa.2 _ _ (h2 E),
            hqa.2 _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]
    · next Ts =>
      obtain ⟨vs, h1, h2, hs, ha⟩ := inhab_list hTW (ih r) Ts h
      refine ⟨.TupleV vs, ⟨.tuple h1, fun E => hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ (h2 E)]⟩, fun hr qa hq n => ?_,
        by simp only [noAsmV, ha]⟩
      have hS := sameUpto_sameR (P := P) (Oracle.soundRest_withAnswers hO.toSoundRest qa)
      by_cases hn : 0 < n
      · exact (hS.tuple hn).2 (hs hr qa hq n)
      · exact hS.zero (by omega)
    · next Ts U =>
      obtain ⟨hnf, h⟩ := (Bool.and_eq_true _ _).mp h
      replace hC := hC hnf
      rcases (Bool.or_eq_true _ _).mp h with h | h
      swap
      · -- a function that returns on no argument
        simp only [Bool.and_eq_true] at h
        obtain ⟨v, h1, a1⟩ := tcvB_typed hO hR hC (fun s tps Fs h => (hqe false s tps Fs h).1) n U h.2.2
        obtain ⟨hcg, hss⟩ := neverV_congruent hO hTW Ts v
        have hcg := hTW.true_detC (.congruent P (neverV Ts v)) (by simp [Question.IsExt]) hcg
        have ht := tcad_neverV hO hR hC (Ts := Ts) a1 h.2.1 h1
        have hac : noAsmV (safeAll P) (neverV Ts v) = true := noAsmV_neverV a1
        refine ⟨neverV Ts v, ⟨ht, fun E => ?_⟩, fun _ => hss, hac⟩
        have hf : O.DetC QEquiv.SQ (.function_has_type P (.Env [] E) (neverV Ts v) Ts U) true :=
          hTW.step fun qa hqa => by
            simp only [Oracle.rhsWith, decide_eq_true_eq]
            intro vs fuel r
            simp [apply_neverV]
        have h4' : O.DetC QEquiv.SQ (.function_terminates P (.Env [] E) (neverV Ts v) Ts) true :=
          hTW.step fun qa hqa => by
            have hp := hP h.1
            obtain ⟨_, _, _, _, _, ft⟩ := P
            cases ft
            · simp only [Oracle.rhsWith]
            · simp [partialFns] at hp
        have hadm : admitted O P (.FunctionType Ts U) (neverV Ts v) = true :=
          hC.never _ _ _ a1 (admissible_of_tcv (by simp only [erase]) ht)
        exact hTW.step fun qa hqa => by
          have h3 := hqa.2 _ _ hf
          have h4 := hqa.2 _ _ h4'
          have h5 := hqa.2 _ _ hcg
          simp only [neverV] at h3 h4 h5 hadm ⊢
          simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, hadm,
            param_types_const, h3, h4, h5, decide_true, Bool.and_self]
      simp only [Bool.and_eq_true] at h
      exact ⟨_, inhabR_constV hO hTW hC Ts (Inox.Lowered.tyEq_eq _ _ _ h.1.1) h.1.2 (ih true U h.2).choose_spec⟩
    · next s args =>
      obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨-, hc⟩, h⟩ := h
      split at h
      · next s0 tparams eq hs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hl, h⟩ := h
        obtain ⟨⟨c, s1, fs1⟩, -, hf⟩ := List.any_eq_true.mp h
        dsimp only at hf
        simp only [Bool.and_eq_true] at hf
        obtain ⟨hq, hf⟩ := hf
        split at hf
        · next c' s' fs hk =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hf
          obtain ⟨hs'', hf⟩ := hf
          rw [hs''] at hk
          have hE := erc_bind_types erc_nil tparams args
            fun U hU => pair_closed (List.all_eq_true.mp hc U hU)
          obtain ⟨vs, h1, h2, hss, ha⟩ := inhab_fields hTW (ih r)
            (σ' := fun x => (tparams.zip (erase_all args)).lookup x) hE
            (zip_erase_lookup tparams args) fs hf
          have hct : ctorTys (pCs (.Program fns cs ss is eqs ft)) (pSs (.Program fns cs ss is eqs ft)) s
              (erase_all args) c = some ((param_types fs).map (esubst fun x => (tparams.zip (erase_all args)).lookup x)) := by
            simp only [ctorTys, pCs, pSs] at hk hs ⊢
            rw [hk, hs]
            simp [erase_all_len, hl]
          have hq' : eq = none ∨ sortEq (pSs (.Program fns cs ss is eqs ft)) s = true ∧
              QeOk O (.Program fns cs ss is eqs ft) r s (erase_all args)
                ((param_types fs).map (esubst fun x => (tparams.zip (erase_all args)).lookup x)) := by
            cases eq with
            | none => exact .inl rfl
            | some f =>
              simp only [Option.isNone_some, Bool.false_or] at hq
              obtain ⟨Fs, hF, hFq⟩ := (Option.any_eq_true _ _).mp hq
              rw [hct] at hF
              cases hF
              exact .inr ⟨by simp only [pSs] at hs; simp [sortEq, pSs, hs], hqe _ _ _ _ hFq⟩
          have hty : ∀ E, O.DetC QEquiv.SQ (.has_type (.Program fns cs ss is eqs ft) (.Env [] E)
              (.ADTV c (erase_all args) vs) (.ADTType s args)) true := fun E => by
            simp only [pCs, pSs] at hk hs
            exact hTW.step fun qa hqa => by
              simp only [Oracle.rhsWith, hk, hs, env_types, Inox.Bridge.resolve_all_empty hO,
                hqa.2 _ _ (h2 []), decide_true, Bool.and_self]
          refine ⟨.ADTV c (erase_all args) vs, ⟨.adt (hA := ⟨trivial⟩) hct h1 (fun hs' => ?_) rfl, hty⟩,
            fun hr => ?_, by simp only [noAsmV, ha]⟩
          · rcases hq' with rfl | hq'
            · simp only [pSs] at hs
              simp [sortEq, pSs, hs] at hs'
            · exact hq'.2.1
          · rcases hq' with rfl | hq'
            · intro qa hqa n
              refine sameR_adt ?_ (hss hr qa hqa n)
              simp only [pCs, pSs] at hk hs
              simp only [sort_equality, hk, hs]
            · exact hq'.2.2 hr args c vs rfl hq'.1 hct hty
        · cases hf
      · cases h
    · cases h

/-- A type of `inhabited` has a value. -/
theorem inhabited_typed (hO : O.Sound) (hTW : O.Answered) (hC : O.AdmitsConsts P) {pt : Bool}
    (hP : pt = true → partialFns P = true) (n : Nat) (T : Ty)
    (h : inhabited pt (pCs P) (pSs P) n T = true) : ∃ v, Inhab O P T v :=
  (inhabitedR_typed hO hTW (fun _ => hC) hP noQe_ok n [] false T h).imp fun _ h => h.1

/-- The parameters of `inhabited` types have values of their types. -/
theorem inhabited_params (hO : O.Sound) (hTW : O.Answered) (hC : O.AdmitsConsts P) {pt : Bool}
    (hP : pt = true → partialFns P = true) {n : Nat} :
    ∀ ps : List Param, (ps.all fun | .Param _ T => inhabited pt (pCs P) (pSs P) n T) = true →
      ∃ vs, ∀ E, O.params_have_types P (.Env [] E) vs ps = true := by
  have key : ∀ ps : List Param, (ps.all fun | .Param _ T => inhabited pt (pCs P) (pSs P) n T) = true →
      ∃ vs, ∀ E, O.DetC QEquiv.SQ (.params_have_types P (.Env [] E) vs ps) true := by
    intro ps
    induction ps with
    | nil => exact fun _ => ⟨[], fun _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]⟩
    | cons p ps ihp =>
      obtain ⟨x, T⟩ := p
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨v, -, h1⟩ := inhabited_typed hO hTW hC hP n T h.1
      obtain ⟨vs, h2⟩ := ihp h.2
      exact ⟨v :: vs, fun E => hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ (h1 E), hqa.2 _ _ (h2 _), Bool.and_self]⟩
  exact fun ps h => (key ps h).imp fun vs hv E =>
    hTW.detC (.params_have_types P (.Env [] E) vs ps) _ (hv E)

end Inox.Joined
