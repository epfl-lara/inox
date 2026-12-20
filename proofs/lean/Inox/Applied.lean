/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge
import Inox.ClassCodes

/-!
# Applications of function values, for the bridge

What the bridge needs of an application of a function value, from the semantics alone: its
result has the type that the oracle's typing of the function value gives it (`apply_has_type`),
and function values of one class applied to arguments that are the same values of Logos have
results that are the same value of Logos (`apply_trV`), where the oracle answers alike on
equivalent values (`Oracle.Respects`). The arguments are integers, Booleans, bit-vectors or
function values (`ArgTy`): values of these types that are the same value of Logos are of one
class (`same_of_trV`), and the oracle types them as the bridge does.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Semantics
open Inox.Equivalent
open Inox.Classes

/-- The environment without variables. -/
abbrev noEnv : Env := .Env [] []

/-- The types of the arguments and of the results of the applications of the bridge. -/
def ArgTy : Ty → Prop
  | .IntegerType | .BooleanType => True
  | .BVType _ w => 0 < w
  | .FunctionType _ _ => True
  | _ => False

/-- The types of `Ts` are of `ArgTy`. -/
def ArgTys (Ts : List Ty) : Prop := ∀ T ∈ Ts, ArgTy T

/-- A value of the type `T` whose applications, where it is a function value, don't depend on
the truth of quantifiers: the evaluator of the proofs, which gives quantifiers a truth value,
applies it as the semantics does, to results that are such values too. -/
def PureAt (O : Oracle) (P : Program) : Ty → Value → Prop
  | .FunctionType _ B, f => (∀ n vs, fapply noGraph O P n f vs = apply O P true n f vs) ∧
      ∀ n vs r, apply O P true n f vs = .Ok r → PureAt O P B r
  | _, _ => True

/-- The typing of function values by the oracle `O` in the program `P`, of the function values
whose applications don't depend on the truth of quantifiers (`PureAt`). -/
@[instance_reducible]
def oracleTyping (O : Oracle) (P : Program) : FunTyping :=
  ⟨fun v As B => O.Det (.has_type P noEnv v (.FunctionType As B)) true ∧
    PureAt O P (.FunctionType As B) v⟩

variable {O : Oracle} {P : Program} {D : List Data}

/-- The oracle types the values of the types of `ArgTy` that are not function values as the
bridge does. -/
theorem has_type_of_hasV_arg [FunTyping] (hO : O.Sound) (env : Env) {v : Value} {T : Ty}
    (hT : ArgTy T) (hf : ∀ As B, T ≠ .FunctionType As B) (h : HasV D v T) :
    O.has_type P env v T = true := by
  cases T <;> simp only [ArgTy] at hT
  case IntegerType => obtain ⟨i, rfl⟩ := hasV_int h; rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl
  case BooleanType => obtain ⟨b, rfl⟩ := hasV_bool h; rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl
  case BVType s w =>
    obtain ⟨x, rfl, hw, h0, hx⟩ := hasV_bv h
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    simp only [prim_has_type, decide_true, Bool.and_self, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, by rw [pow2_eq (Int.le_of_lt hw)]; exact hx⟩
  case FunctionType As B => exact absurd rfl (hf As B)

/-- A value that the oracle types at a type of `ArgTy` is a value of the bridge of that type,
where the function values are typed by the oracle. -/
theorem hasV_of_has_type_arg (hO : O.Sound) {v : Value} {T : Ty} (hT : ArgTy T)
    (hF : FragTy D T) (hw : O.WF (.has_type P noEnv v T)) (h : O.has_type P noEnv v T = true)
    (hp : PureAt O P T v) :
    let := oracleTyping O P; HasV D v T := by
  letI := oracleTyping O P
  have h0 := h
  rw [hO.has_type _ _ _ _ hw] at h
  cases T <;> simp only [ArgTy] at hT
  case IntegerType => cases v <;> simp at h; trivial
  case BooleanType => cases v <;> simp at h; trivial
  case BVType s w =>
    cases v <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, h0, hx⟩ := h
    exact hasV_bv_of hT h0 (by rw [pow2_eq (Int.le_of_lt hT)] at hx; exact hx)
  case FunctionType As B =>
    cases v <;> simp at h
    simp only [HasV]
    exact ⟨hF, hO.det_true hw h0, hp⟩

/-- The lists of values that the oracle types at types of `ArgTy` and of the bridge. -/
theorem have_types_iff (hO : O.Sound) (env : Env) : ∀ {vs : List Value} {Ts : List Ty},
    O.WF (.have_types P env vs Ts) →
    (O.have_types P env vs Ts = true ↔ List.Forall₂ (fun v T => O.has_type P env v T = true) vs Ts)
  | [], [], hw => by rw [hO.have_types _ _ _ _ hw]; simp
  | [], _ :: _, hw => by rw [hO.have_types _ _ _ _ hw]; simp
  | _ :: _, [], hw => by rw [hO.have_types _ _ _ _ hw]; simp
  | v :: vs, T :: Ts, hw => by
    rw [hO.have_types _ _ _ _ hw]
    simp only [Bool.and_eq_true, List.forall₂_cons]
    exact ⟨fun h => ⟨h.1, (have_types_iff hO env (hO.wf_have_types_tail' hw h.1)).1 h.2⟩,
      fun h => ⟨h.1, (have_types_iff hO env (hO.wf_have_types_tail' hw h.1)).2 h.2⟩⟩

/-- The result of applying a function value that the oracle types to arguments of the types of
its parameters is of the type of its results. -/
theorem apply_has_type (hO : O.Sound) {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (hfw : O.WF (.has_type P env f (.FunctionType As B)))
    (hf : O.has_type P env f (.FunctionType As B) = true) {vs : List Value}
    (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) : O.has_type P env r B = true := by
  have hf0 := hf
  rw [hO.has_type _ _ _ _ hfw] at hf
  cases f <;> simp only [Bool.and_eq_true, reduceCtorEq] at hf
  have h := hf.1.2
  rw [hO.function_has_type _ _ _ _ _ (hO.wf_function_has_type hfw hf0)] at h
  simp only [decide_eq_true_eq] at h
  have h := h vs n r
  simp only [ha, decide_true, Bool.not_true, Bool.false_or, hvs, Bool.and_eq_true] at h
  exact h.2.2

/-- Values of a type of `ArgTy` that are the same value of Logos are of one class. -/
theorem same_of_trV [FunTyping] {v w : Value} {T : Ty} (hT : ArgTy T) (hv : HasV D v T) (hw : HasV D w T)
    (h : trV D v = trV D w) : Same v w := by
  cases T <;> simp only [ArgTy] at hT
  case IntegerType =>
    obtain ⟨i, rfl⟩ := hasV_int hv; obtain ⟨j, rfl⟩ := hasV_int hw
    simp only [trV, SmtValue.Numeral.injEq] at h; subst h; exact Same.refl _
  case BooleanType =>
    obtain ⟨i, rfl⟩ := hasV_bool hv; obtain ⟨j, rfl⟩ := hasV_bool hw
    simp only [trV, SmtValue.Boolean.injEq] at h; subst h; exact Same.refl _
  case BVType s w =>
    obtain ⟨x, rfl, -⟩ := hasV_bv hv; obtain ⟨y, rfl, -⟩ := hasV_bv hw
    simp only [trV, SmtValue.Binary.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Same.refl _
  case FunctionType As B =>
    cases v <;> try (simp [HasV] at hv; done)
    cases w <;> try (simp [HasV] at hw; done)
    simp only [trV, SmtValue.Numeral.injEq] at h
    exact funCode_eq_iff.1 h

/-- Lists of values of types of `ArgTy` that are the same values of Logos are of one class. -/
theorem sames_of_trV [FunTyping] : ∀ {vs ws : List Value} {Ts : List Ty}, ArgTys Ts →
    List.Forall₂ (HasV D) vs Ts → List.Forall₂ (HasV D) ws Ts →
    vs.map (trV D) = ws.map (trV D) → Sames vs ws
  | [], [], _, _, _, _, _ => Sames.nil
  | _ :: _, _ :: _, _ :: _, hT, .cons hv hvs, .cons hw hws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact Sames.cons (same_of_trV (hT _ List.mem_cons_self) hv hw h.1)
      (sames_of_trV (fun T hm => hT T (List.mem_cons_of_mem _ hm)) hvs hws h.2)

/-- Function values of one class applied to arguments of one class have results that are the
same value of Logos. -/
theorem apply_trV (hR : O.Respects) (D : List Data) {n : Int} {f g : Value} {vs ws : List Value}
    (hf : Same f g) (hv : Sames vs ws) {r s : Value} (hr : apply O P true n f vs = .Ok r)
    (hs : apply O P true n g ws = .Ok s) : trV D r = trV D s := by
  obtain ⟨s', hs', hsame⟩ := (apply_same hR n hf hv).rr.ok hr
  rw [hs] at hs'
  cases hs'
  exact trV_same D hsame

/-- The oracle types the values of the types of `ArgTy` as the bridge does, where the bridge
types the function values as the oracle does. -/
theorem det_of_hasV_arg' (hO : O.Sound) {v : Value} {T : Ty} (hT : ArgTy T)
    (h : let := oracleTyping O P; HasV D v T) : O.Det (.has_type P noEnv v T) true := by
  letI := oracleTyping O P
  by_cases hf : ∀ As B, T ≠ .FunctionType As B
  · have hw : O.WF (.has_type P noEnv v T) := by
      cases T <;> simp only [ArgTy] at hT <;> first | wf_leaf | exact absurd rfl (hf _ _)
    exact hO.det_true hw (has_type_of_hasV_arg hO noEnv hT hf h)
  · simp only [not_forall, not_not] at hf
    obtain ⟨As, B, rfl⟩ := hf
    cases v <;> try (simp [HasV] at h; done)
    exact h.2.1

/-- A function value of the bridge that the oracle types is applied as the semantics applies
it. -/
theorem pure_of_hasV (O : Oracle) (P : Program) {D : List Data} {f : Value} {As : List Ty}
    {B : Ty} (h : let := oracleTyping O P; HasV D f (.FunctionType As B)) :
    PureAt O P (.FunctionType As B) f := by
  letI := oracleTyping O P
  cases f <;> try (simp [HasV] at h; done)
  exact h.2.2

theorem fapply_none_of_hasV (O : Oracle) (P : Program) {D : List Data} {f : Value}
    {As : List Ty} {B : Ty} (h : letI := oracleTyping O P; HasV D f (.FunctionType As B))
    (n : Int) (vs : List Value) : fapply noGraph O P n f vs = apply O P true n f vs :=
  (pure_of_hasV O P h).1 n vs

theorem has_type_of_hasV_arg' (hO : O.Sound) {v : Value} {T : Ty} (hT : ArgTy T)
    (h : letI := oracleTyping O P; HasV D v T) : O.has_type P noEnv v T = true :=
  hO.det (det_of_hasV_arg' hO hT h)

theorem have_types_of_hasV (hO : O.Sound) : ∀ {vs : List Value} {Ts : List Ty}, ArgTys Ts →
    (letI := oracleTyping O P; List.Forall₂ (HasV D) vs Ts) →
    List.Forall₂ (fun v T => O.has_type P noEnv v T = true) vs Ts
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hT, .cons hv hvs =>
    .cons (has_type_of_hasV_arg' hO (hT _ List.mem_cons_self) hv)
      (have_types_of_hasV hO (fun T hm => hT T (List.mem_cons_of_mem _ hm)) hvs)

theorem have_types_wf_of_hasV (hO : O.Sound) : ∀ {vs : List Value} {Ts : List Ty}, ArgTys Ts →
    (letI := oracleTyping O P; List.Forall₂ (HasV D) vs Ts) →
    O.WF (.have_types P noEnv vs Ts)
  | [], [], _, _ => by wf_leaf
  | _ :: _, _ :: _, hT, .cons hv hvs =>
    wf_have_types_cons (det_of_hasV_arg' hO (hT _ List.mem_cons_self) hv) fun _ =>
      have_types_wf_of_hasV hO (fun T hm => hT T (List.mem_cons_of_mem _ hm)) hvs

/-- A dispatcher of the function values from `As` to `B`, types of `ArgTy`, is one of the
typing of the programs without a graph, where the oracle types the function values and answers
alike on equivalent values: the applications of the semantics give results of its type, the same
value of Logos for functions and arguments that are the same values of Logos. -/
theorem appSig_noGraph (hO : O.Sound) (hR : O.Respects) {s : Sig} {As : List Ty} {B : Ty}
    (happ : s.app = true) (hps : s.params.map Prod.snd = .FunctionType As B :: As)
    (hret : s.ret = B) (hAs : ArgTys As) (hB : ArgTy B)
    (hno : match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd)
    (hne : ∀ fs cs ss is eq ft, P = .Program fs cs ss is eq ft → eq = .NoFunctionEquality) :
    let := oracleTyping O P; AppSig noGraph O P D s := by
  letI := oracleTyping O P
  refine ⟨happ, rfl, hno, fun n f vs v hvs ha => ?_, fun n f vs v f' vs' hvs hvs' he ha => ?_,
    fun _ T f g c hT hf hg he => ?_⟩
  rotate_left 2
  · -- the program doesn't compare function values
    have hT' : T = .FunctionType As B := by
      cases hp : s.params with
      | nil => simp [hp] at hps
      | cons q qs =>
        rw [hp] at hps hT
        simp only [List.map_cons, List.cons.injEq] at hps
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hT
        rw [← hT, hps.1]
    subst hT'
    cases f <;> try (simp [HasV] at hf; done)
    rw [hO.value_eq] at he
    cases P with
    | Program fs cs ss is eq ft =>
      have := hne fs cs ss is eq ft rfl
      subst this
      simp at he
  · rw [hps] at hvs
    rw [hret]
    cases hvs with
    | cons hf hvs =>
    have hfp : PureAt O P (.FunctionType As B) f := by
      cases f <;> try (simp [HasV] at hf; done)
      exact hf.2.2
    rw [hfp.1] at ha
    have hfT := has_type_of_hasV_arg' (P := P) hO (T := .FunctionType As B) trivial hf
    have hF : FragTy D B := by
      cases f <;> try (simp [HasV] at hf; done)
      exact hf.1.2
    have hfD := det_of_hasV_arg' (P := P) hO (T := .FunctionType As B) trivial hf
    have hr := apply_has_type hO ⟨_, hfD⟩ hfT
      ((have_types_iff hO noEnv (have_types_wf_of_hasV hO hAs hvs)).2
        (have_types_of_hasV hO hAs hvs)) ha
    have hf0 : O.has_type P noEnv f (.FunctionType As B) = true := hO.det hfD
    have hfn : O.function_has_type P noEnv f As B = true := by
      cases f <;> try (simp [HasV] at hf; done)
      rw [hO.has_type _ _ _ _ ⟨_, hfD⟩] at hf0
      simp only [Bool.and_eq_true] at hf0
      exact hf0.1.2
    have hfw : O.WF (.function_has_type P noEnv f As B) := by
      cases f <;> try (simp [HasV] at hf; done)
      exact hO.wf_function_has_type ⟨_, hfD⟩ (hO.det hfD)
    exact hasV_of_has_type_arg hO hB hF (hO.wf_apply_result hfw hfn
      ((have_types_iff hO noEnv (have_types_wf_of_hasV hO hAs hvs)).2
        (have_types_of_hasV hO hAs hvs)) ha) hr (hfp.2 _ _ _ ha)
  · rw [hps] at hvs hvs'
    cases hvs with
    | cons hf hvs =>
    cases hvs' with
    | cons hf' hvs' =>
    simp only [List.map_cons, List.cons.injEq] at he
    refine ⟨n, ?_⟩
    have hfp : PureAt O P (.FunctionType As B) f := by
      cases f <;> try (simp [HasV] at hf; done)
      exact hf.2.2
    have hfp' : PureAt O P (.FunctionType As B) f' := by
      cases f' <;> try (simp [HasV] at hf'; done)
      exact hf'.2.2
    rw [hfp.1] at ha
    rw [hfp'.1]
    obtain ⟨v', hv', hsame⟩ := (apply_same hR n
      (same_of_trV (T := .FunctionType As B) trivial hf hf' he.1)
      (sames_of_trV hAs hvs hvs' he.2)).rr.ok ha
    exact ⟨v', hv', trV_same D hsame⟩

end Inox.Bridge
