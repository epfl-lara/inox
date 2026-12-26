/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ContractCheck
public import Inox.Joined.DomainContracts
public import Inox.Joined.LamHasType
public import Inox.TypedTerms.Results
public import Inox.Joined.TypeWitness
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
# Types of function values whose typing is decided

Whether a function value is of a type may be undetermined, where the values of its applications or
the contracts of the type depend on answers that nothing determines. A function value whose
applications have values in the evaluator of the proofs, at a type of parameters and results whose
contracts have values (`decTyB`), is of the type unless its typing is determined to fail
(`has_type_of_open_fn`): the arguments that Inox names where it isn't of the type
(`Inox.TypedTerms.ArgWit`) are then all there is to say.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered Inox.Local Inox.TypedTerms

set_option linter.unusedSectionVars false

/-- What a kind that `kd` gives says: the expression has a value of it. -/
def KindsOk (O : Oracle) (P : Program) (kd : List (Id × SK) → Expr → Option SK) : Prop :=
  ∀ Γ e k env, kd Γ e = some k → EnvK Γ env → ∃ v, Evs O P env e v ∧ k.has v

/-- The kinds of the expressions that call only functions of `fk`. -/
def kindE (fk : GFK) (Γ : List (Id × SK)) (e : Expr) : Option SK := (tk false fk Γ e).map Prod.fst

theorem kindE_ok {O : Oracle} (hO : O.Sound) {P : Program} {fk : GFK} (hfk : fkOk false P fk = true) :
    KindsOk O P (kindE fk) := fun _ _ _ _ h hE => by
  obtain ⟨⟨k, n⟩, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨v, hv, hk⟩ := tk_total hO hfk hk hE
  exact ⟨v, ⟨n, hv⟩, hk⟩

/-- The kinds `Γ` of variables and that of the variable `x` of the type `T`. -/
def bindK (Γ : List (Id × SK)) (x : Id) (T : Ty) : List (Id × SK) :=
  match tyK 32 [] T with
  | some k => (x, k) :: Γ
  | none => Γ.filter fun p => !decide (p.1 = x)

/-- The kinds `Γ` of variables and those of the parameters `ps`. -/
def bindKs (Γ : List (Id × SK)) : List Param → List (Id × SK)
  | [] => Γ
  | .Param x T :: ps => bindKs (bindK Γ x T) ps

mutual
/-- The typing of every value at the type is determined, where the variables have values of the kinds
`Γ`: its contracts are predicates of the kind of Booleans by `kd`, which have values. -/
def decTyB (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (kd : List (Id × SK) → Expr → Option SK) (Γ : List (Id × SK)) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .BVType _ _ | .FPType _ _ => true
  | .RefinementType x B p => decTyB cs ss part kd Γ B && decide (kd (bindK Γ x B) p = some .bool)
  | .TupleType Ts => decTysB cs ss part kd Γ Ts
  | T => (part && typedPart cs ss T || totalTy cs ss T) && tyBeq (erase T) T && tyBeq (erase (Intended.resolveT [] T)) T &&
      tcvTy ss (tcvSorts cs ss) T
/-- `decTyB` of each type. -/
def decTysB (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (kd : List (Id × SK) → Expr → Option SK) (Γ : List (Id × SK)) : List Ty → Bool
  | [] => true
  | T :: Ts => decTyB cs ss part kd Γ T && decTysB cs ss part kd Γ Ts
end

/-- `decTyB` of the type of each parameter, in the scope of those before it. -/
def decPsB (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (kd : List (Id × SK) → Expr → Option SK) (Γ : List (Id × SK)) : List Param → Bool
  | [] => true
  | .Param x T :: ps => decTyB cs ss part kd Γ T && decPsB cs ss part kd (bindK Γ x T) ps

/-- Function types, whose parameters and results are of types whose typing is determined. -/
def decFnB (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (kd : List (Id × SK) → Expr → Option SK) : Ty → Bool
  | .FunctionType Ts U => decTysB cs ss part kd [] Ts && decTyB cs ss part kd [] U
  | .PiType ps U => decide (param_ids ps).Nodup && decPsB cs ss part kd [] ps &&
      decTyB cs ss part kd (bindKs [] ps) U
  | _ => false

variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}

/-- Where `part` says so, the functions of the program are partial. -/
def PartOk (part : Bool) (ft : FunctionTypes) : Prop := part = true → ft = .PartialFunctions

section
variable [KeepsAdmitted O (.Program fs cs ss is fe ft)] (hO : O.Sound)
  (hTW : O.TypingWF (.Program fs cs ss is fe ft))
include hO hTW

theorem envK_bindK {Γ : List (Id × SK)} {E : List Binding} (h : EnvK Γ (.Env [] E)) {x : Id}
    {T : Ty} {v : Value} {E' : List Binding}
    (hv : O.has_type (.Program fs cs ss is fe ft) (.Env [] E') v T = true) :
    EnvK (bindK Γ x T) (.Env [] (.Binding x v :: E)) := by
  unfold bindK
  split
  · next k hk => exact envK_bind h (tyK_has hO hTW hk hv)
  · intro y k hy
    by_cases hyx : y = x
    · subst hyx; rw [lookup_filter_self] at hy; cases hy
    · rw [Inox.TypedTerms.lookup_filter_ne hyx] at hy
      obtain ⟨w, hw, hk⟩ := h y k hy
      exact ⟨w, by simpa [env_vars, lookup_var, hyx] using hw, hk⟩

variable {part : Bool} (hpart : PartOk part ft) {kd : List (Id × SK) → Expr → Option SK}
  (hkd : KindsOk O (.Program fs cs ss is fe ft) kd)
include hpart hkd

mutual
/-- A typing at a type of `decTyB` that isn't determined to fail holds. -/
theorem typed_of_open : ∀ {T : Ty} {Γ : List (Id × SK)}, decTyB cs ss part kd Γ T = true →
    ∀ {E : List Binding}, EnvK Γ (.Env [] E) → ∀ {v : Value},
      openAns O (.has_type (.Program fs cs ss is fe ft) (.Env [] E) v T) = true →
        O.has_type (.Program fs cs ss is fe ft) (.Env [] E) v T = true
  | .RefinementType x B p, Γ, h, E, hE, v, ho => by
    simp only [decTyB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ho := open_type hTW ho
    simp only [Oracle.rhsWith, Bool.and_eq_true] at ho
    have hB := typed_of_open h.1 hE ho.1
    refine (has_type_ref hO hTW).mpr ⟨hB, ?_⟩
    obtain ⟨_, ⟨n, hn⟩, b, rfl⟩ := hkd _ _ _ _ h.2 (envK_bindK hO hTW hE (x := x) hB)
    obtain ⟨⟨β, hd⟩, hh⟩ := Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hn)
    simp only [env_bind]
    rw [hh]
    have hb : β = b := (hTW.detC _ _ hd).symm.trans hh
    subst hb
    exact (((openAns_consistent hTW).2 _ _ hd).symm.trans ho.2)
  | .TupleType Ts, Γ, h, E, hE, v, ho => by
    simp only [decTyB] at h
    have ho := open_type hTW ho
    simp only [Oracle.rhsWith] at ho
    cases v <;> simp only [Bool.false_eq_true] at ho
    exact (has_type_tuple hO hTW).mpr ⟨_, rfl, typeds_of_open h hE ho⟩
  | .IntegerType, _, _, _, _, _, ho | .BooleanType, _, _, _, _, _, ho | .UnitType, _, _, _, _, _, ho
  | .CharType, _, _, _, _, _, ho | .RealType, _, _, _, _, _, ho | .StringType, _, _, _, _, _, ho
  | .RoundingModeType, _, _, _, _, _, ho | .BVType _ _, _, _, _, _, _, ho
  | .FPType _ _, _, _, _, _, _, ho => by
    have ho := open_type hTW ho
    simp only [Oracle.rhsWith] at ho
    exact (has_type_prim hO hTW (by simp)).mpr ho
  | .FunctionType _ _, _, h, _, _, _, ho | .PiType _ _, _, h, _, _, _, ho
  | .SigmaType _ _, _, h, _, _, _, ho | .ADTType _ _, _, h, _, _, _, ho
  | .SetType _, _, h, _, _, _, ho | .BagType _, _, h, _, _, _, ho
  | .MapType _ _, _, h, _, _, _, ho | .TypeParameter _, _, h, _, _, _, ho
  | .PropType, _, h, _, _, _, ho => by
    simp only [decTyB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp, he⟩, hr⟩, ht⟩ := h
    have he := tyBeq_eq _ _ he
    have hr := tyBeq_eq _ _ hr
    have := tcv_of_typed (A := .admitted O (.Program fs cs ss is fe ft)) hO hTW _ [] _ _
      (hr.symm ▸ ht) (open_type hTW ho)
    rw [hr] at this
    rcases Bool.or_eq_true _ _ ▸ hp with hp | hp
    · simp only [Bool.and_eq_true] at hp
      exact typed_of_typedPart hO hTW (hpart hp.1) hp.2 he _ this
    · exact hTW.detC (.has_type _ _ _ _) _ (typed_of_tcv hO hTW _ (.inr hp) he _ this)
/-- `typed_of_open` of each value. -/
theorem typeds_of_open : ∀ {Ts : List Ty} {Γ : List (Id × SK)}, decTysB cs ss part kd Γ Ts = true →
    ∀ {E : List Binding}, EnvK Γ (.Env [] E) → ∀ {vs : List Value},
      openAns O (.have_types (.Program fs cs ss is fe ft) (.Env [] E) vs Ts) = true →
        List.Forall₂ (fun v t => O.has_type (.Program fs cs ss is fe ft) (.Env [] E) v t = true) vs Ts
  | [], _, _, _, _, vs, ho => by
    have ho := open_types hTW ho
    cases vs with
    | nil => exact .nil
    | cons => simp only [Oracle.rhsWith] at ho; cases ho
  | T :: Ts, Γ, h, E, hE, vs, ho => by
    simp only [decTysB, Bool.and_eq_true] at h
    have ho := open_types hTW ho
    cases vs with
    | nil => simp only [Oracle.rhsWith] at ho; cases ho
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at ho
      exact .cons (typed_of_open h.1 hE ho.1) (typeds_of_open h.2 hE ho.2)
end

/-- `typed_of_open` of the arguments of a dependent function, which have values of the kinds of the
parameters. -/
theorem params_of_open : ∀ {ps : List Param} {Γ : List (Id × SK)},
    decPsB cs ss part kd Γ ps = true → ∀ {E : List Binding}, EnvK Γ (.Env [] E) →
    ∀ {vs : List Value},
      openAns O (.params_have_types (.Program fs cs ss is fe ft) (.Env [] E) vs ps) = true →
        ParamsTyped O (.Program fs cs ss is fe ft) (.Env [] E) vs ps ∧
          EnvK (bindKs Γ ps) (.Env [] (bindArgs ps vs E))
  | [], _, _, _, hE, vs, ho => by
    have ho := open_params hTW ho
    cases vs with
    | nil => exact ⟨trivial, hE⟩
    | cons => simp only [Oracle.rhsWith] at ho; cases ho
  | .Param x T :: ps, Γ, h, E, hE, vs, ho => by
    simp only [decPsB, Bool.and_eq_true] at h
    have ho := open_params hTW ho
    cases vs with
    | nil => simp only [Oracle.rhsWith] at ho; cases ho
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at ho
      have hv := typed_of_open hO hTW hpart hkd h.1 hE ho.1
      obtain ⟨h1, h2⟩ := params_of_open h.2 (envK_bindK hO hTW hE (x := x) hv) ho.2
      exact ⟨⟨hv, h1⟩, h2⟩

omit hpart hkd in
/-- A value of an application in the evaluator of the proofs is its only one with any answers that
agree with determination. -/
theorem apply_with_eq {P : Program} {qa : Question → Bool} (hqa : O.ConsistentC qa) {f : Value}
    {vs : List Value}
    {n m : Int} {r q : Value} (h : fapply noGraph O P n f vs = .Ok r)
    (ha : apply_with O qa P true m f vs = .Ok q) : q = r := by
  rw [Inox.FMono.feq_apply (fun _ env e => Inox.FMono.feval_eq_asmC O P (n - 1) env e)] at h
  exact Inox.BridgeWith.apply_ok_unique hO ha ((Inox.AnswerMono.le_apply_of (Int.le_refl n)
    (fun _ e env => Inox.AnswerMono.eval_mono hO (Inox.Truth.ansLe_asmC hO hTW hqa)
      (Int.le_refl _) e env) f vs).ok h)

omit hpart hkd in
theorem apply_with_ok {P : Program} {qa : Question → Bool} (hqa : O.ConsistentC qa) {f : Value}
    {vs : List Value} {n : Int} {r : Value} (h : fapply noGraph O P n f vs = .Ok r) :
    apply_with O qa P true n f vs = .Ok r := by
  rw [Inox.FMono.feq_apply (fun _ env e => Inox.FMono.feval_eq_asmC O P (n - 1) env e)] at h
  exact (Inox.AnswerMono.le_apply_of (Int.le_refl n)
    (fun _ e env => Inox.AnswerMono.eval_mono hO (Inox.Truth.ansLe_asmC hO hTW hqa)
      (Int.le_refl _) e env) f vs).ok h

/-- A function value of the erasure of a type of `decFnB`, whose applications have values, is of the
type unless its typing is determined to fail. -/
theorem has_type_of_open_fn {T : Ty} {E : List Binding} (hT : decFnB cs ss part kd T = true)
    {ps : List Param} {U : Ty} {dep : Bool} (hparts : fnParts T = some (ps, U, dep))
    (hdom : domOkP (totalFns (.Program fs cs ss is fe ft)) ps) {v : Value}
    (hdet : AppsDet O (.Program fs cs ss is fe ft) v (erase_params ps))
    (he : O.has_type (.Program fs cs ss is fe ft) (.Env [] E) v (erase T) = true)
    (ho : ¬O.DetC QEquiv.SQ (.has_type (.Program fs cs ss is fe ft) (.Env [] E) v T) false) :
    O.has_type (.Program fs cs ss is fe ft) (.Env [] E) v T = true := by
  replace ho : openAns O (.has_type (.Program fs cs ss is fe ft) (.Env [] E) v T) = true := by
    simpa only [openAns, decide_eq_true_eq] using ho
  have hE : EnvK [] (.Env [] E) := fun _ _ h => by simp at h
  replace ho := open_type hTW ho
  cases T <;> simp only [decFnB, Bool.false_eq_true] at hT
  · rename_i Ts U'
    simp only [fnParts] at hparts
    split at hparts
    swap
    · cases hparts
    simp only [Option.some.injEq, Prod.mk.injEq] at hparts
    obtain ⟨rfl, rfl, rfl⟩ := hparts
    have hpp : erase_params (Ts.map (.Param "")) = erase_all Ts := by
      clear * -
      induction Ts with
      | nil => simp [erase_all]
      | cons T Ts ih => simp [erase_all, ih]
    have hdd : domOks (totalFns (.Program fs cs ss is fe ft)) Ts := by
      clear * - hdom
      induction Ts with
      | nil => trivial
      | cons T Ts ih => exact ⟨hdom.1, ih hdom.2⟩
    rw [hpp] at hdet
    rw [Bool.and_eq_true] at hT
    simp only [erase] at he
    obtain ⟨_, _, _, _, -, hf, -, -⟩ := (has_type_fn hO hTW).mp he
    obtain ⟨_, _, _, _, -, hq, -, -⟩ := (rhs_fn hO _).1 ho
    refine fn_intro hO hTW (admittedFn_of_typed hO hTW he)
      (fun qa hqa vs n r ho ha => fn_result hTW hqa hf ha ho)
      (fun qa hqa vs n r hvs ha => ?_) fun _ qa hqa vs hvs => ?_
    · obtain ⟨m, r0, hr0⟩ := hdet _ _ (open_erases hO hTW Ts hdd (E' := []) hvs)
      cases apply_with_eq hO hTW hqa hr0 ha
      have hty := typeds_of_open hO hTW hpart hkd hT.1 hE hvs
      obtain ⟨qb, hqb, hr⟩ := (open_iff hTW).1 hq
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs m r
      have hv1 := hqb.2 _ _ (hTW.det hO (q := .have_types _ _ _ _) ((have_types_iff hO hTW).mpr hty))
      simp only [apply_with_ok hO hTW hqb hr0, hv1, decide_true, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at this
      exact typed_of_open hO hTW hpart hkd hT.2 hE (openAns_of hqb this.2)
    · obtain ⟨m, r0, hr0⟩ := hdet _ _ (open_erases hO hTW Ts hdd (E' := []) hvs)
      exact ⟨m, r0, apply_with_ok hO hTW hqa hr0⟩
  · rename_i qs U'
    simp only [fnParts] at hparts
    split at hparts
    swap
    · cases hparts
    simp only [Option.some.injEq, Prod.mk.injEq] at hparts
    obtain ⟨rfl, rfl, rfl⟩ := hparts
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨hnd, hps⟩, hU⟩ := hT
    simp only [erase] at he
    obtain ⟨_, _, _, _, -, hf, -, -⟩ := (has_type_fn hO hTW).mp he
    obtain ⟨_, _, _, _, -, hq, -, -⟩ := (rhs_pi hO _).1 ho
    have hs := admittedFn_of_typed hO hTW (As := erase_params qs) (U := U')
      (by rw [erase_all_erase_params]; exact he)
    rw [erase_all_erase_params] at hs
    refine pi_intro hO hTW hs
      (fun qa hqa vs n r bs _ ho ha => fn_result hTW hqa hf ha ho)
      (fun qa hqa vs n r bs hbs hvs ha => ?_) fun _ qa hqa vs hvs => ?_
    · obtain ⟨m, r0, hr0⟩ := hdet _ _ (open_eraseP hO hTW qs hdom (E' := []) hvs)
      cases apply_with_eq hO hTW hqa hr0 ha
      obtain ⟨hty, hEK⟩ := params_of_open hO hTW hpart hkd hps hE hvs
      obtain ⟨qb, hqb, hr⟩ := (open_iff hTW).1 hq
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs m r bs
      have hv1 := hqb.2 _ _
        (hTW.det hO (q := .params_have_types _ _ _ _) ((params_have_types_iff hO hTW).mpr hty))
      simp only [apply_with_ok hO hTW hqb hr0, hbs, hv1, decide_true, Bool.and_self, Bool.not_true,
        Bool.false_or, Bool.and_eq_true] at this
      refine typed_of_open hO hTW hpart hkd hU (fun x k hx => ?_) (openAns_of hqb this.2)
      obtain ⟨w, hw, hk⟩ := hEK x k hx
      refine ⟨w, ?_, hk⟩
      simp only [env_vars] at hw ⊢
      rw [lookup_bindArgs hnd hbs]; exact hw
    · obtain ⟨m, r0, hr0⟩ := hdet _ _ (open_eraseP hO hTW qs hdom (E' := []) hvs)
      exact ⟨m, r0, apply_with_ok hO hTW hqa hr0⟩

end

/-! ## Closures whose applications have values -/

/-- The kinds of the values of the types, where all have one. -/
def kindsOf : List Ty → Option (List SK)
  | [] => some []
  | T :: Ts => match skOf T, kindsOf Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem kindsOf_has {P : Program} (hTW : O.TypingWF P) {E : Env} : ∀ {Ts : List Ty} {ks : List SK},
    kindsOf Ts = some ks → ∀ {vs : List Value}, openAns O (.have_types P E vs Ts) = true →
      SK.hasL ks vs
  | [], _, h, vs, ho => by
    cases h
    have ho := open_types hTW ho
    cases vs with
    | nil => trivial
    | cons => simp only [Oracle.rhsWith] at ho; cases ho
  | T :: Ts, _, h, vs, ho => by
    simp only [kindsOf] at h
    split at h
    · next k ks hk hks =>
      cases h
      have ho := open_types hTW ho
      cases vs with
      | nil => simp only [Oracle.rhsWith] at ho; cases ho
      | cons v vs =>
        simp only [Oracle.rhsWith, Bool.and_eq_true] at ho
        refine ⟨?_, kindsOf_has hTW hks ho.2⟩
        have hv := open_type hTW ho.1
        cases T <;> simp only [skOf, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
          simp only [Oracle.rhsWith] at hv <;> cases v <;>
          simp only [prim_has_type, Bool.false_eq_true] at hv <;> exact ⟨_, rfl⟩
    · cases h

/-- The arguments `vs` bound to the names `xs` before the variables `V`. -/
theorem envK_args {Γ : List (Id × SK)} {V : List Binding} (hV : EnvK Γ (.Env [] V)) :
    ∀ {xs : List Id} {ks : List SK} {vs : List Value}, SK.hasL ks vs → xs.length = ks.length →
      ∃ bs, bind_all xs vs = .Ok bs ∧ EnvK (xs.zip ks ++ Γ) (.Env [] (append_env bs V))
  | [], [], [], _, _ => ⟨[], by simp [bind_all], by simpa [append_env] using hV⟩
  | x :: xs, k :: ks, v :: vs, h, hl => by
    obtain ⟨bs, hb, hE⟩ := envK_args hV (xs := xs) h.2 (by simpa using hl)
    refine ⟨.Binding x v :: bs, by simp [bind_all, hb], ?_⟩
    have := envK_bind hE (x := x) h.1
    simpa [env_bind, append_env] using this
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl
  | [], [], _ :: _, h, _ | _ :: _, _ :: _, [], h, _ => h.elim

/-- The applications of a closure of parameters of integers and Booleans whose body is of a kind have
values. -/
theorem appsDet_closure (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    {kd : List (Id × SK) → Expr → Option SK} (hkd : KindsOk O P kd) {qs : List Param} {b : Expr}
    {V : List Binding} {Γ : List (Id × SK)} (hV : EnvK Γ (.Env [] V)) {Ts : List Ty} {ks : List SK}
    (hks : kindsOf Ts = some ks) (hl : (param_ids qs).length = ks.length)
    (hb : (kd ((param_ids qs).zip ks ++ Γ) b).isSome = true) :
    AppsDet O P (.ClosureV qs b (.Env [] V)) Ts := by
  intro E vs ho
  obtain ⟨bs, hbs, hE⟩ := envK_args hV (kindsOf_has hTW hks ho) hl
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨v, ⟨n, hn⟩, -⟩ := hkd _ _ _ _ hk hE
  have hn := (Inox.FMono.feval_mono_all (n := n) (m := max n 0) (G := noGraph) (P := P) hO
    (Int.le_max_left _ _) b _).ok hn
  refine ⟨max n 0 + 1, v, ?_⟩
  rw [fapplyA_closure]
  simp only [show ¬ (max n 0 + 1 ≤ 0) by omega, dite_false, hbs]
  rwa [show max n 0 + 1 - 1 = max n 0 by omega]

end Inox.Joined
