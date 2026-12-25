/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotPred
public import Inox.Rules.PredUnfold
public import Inox.Lowered.Total
public import Inox.Quant
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The predicates of the query that hold or fail

A predicate of the query whose body is a universal quantifier over integers and Booleans, whose body
has a Boolean value wherever the variables have values of their types (`predTotB`, `qTotB`), holds or
fails at any arguments of the types of its parameters (`ptruth_total`): each instance of the quantifier
is true or false, with any fuel, so the quantifier holds where they are all true and fails where one is
false. This gives `PredTotal` of the predicates of the equations that the graph doesn't answer
(`predTotal_link`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

/-- The kind of the values of the integers and of the Booleans. -/
def primK : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | _ => none

/-- Whether `T` is the type of the integers. -/
def qIntTy : Ty → Bool
  | .IntegerType => true
  | _ => false

/-- Whether `T` is the type of the Booleans. -/
def qBoolTy : Ty → Bool
  | .BooleanType => true
  | _ => false

/-- Whether `e` has a value of the type `T`, with any fuel, wherever the variables of `Γ` have values
of their types, in at most `n` steps of the check: it is made of variables, literals, operations on
integers and Booleans, comparisons of integers or of Booleans, conditionals, and selections of the
fields of the datatypes of `D` of one constructor. -/
def qTotB (D : List Data) : Nat → List (Id × Ty) → Expr → Ty → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, T =>
    match e with
    | .Variable x => match Γ.lookup x with
      | some U => tyBeq U T
      | none => false
    | .IntegerLiteral _ => qIntTy T
    | .BooleanLiteral _ => qBoolTy T
    | .Plus a b | .Minus a b | .Times a b =>
      qIntTy T && qTotB D n Γ a .IntegerType && qTotB D n Γ b .IntegerType
    | .UMinus a => qIntTy T && qTotB D n Γ a .IntegerType
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
      qBoolTy T && qTotB D n Γ a .IntegerType && qTotB D n Γ b .IntegerType
    | .Not a => qBoolTy T && qTotB D n Γ a .BooleanType
    | .And es | .Or es => qBoolTy T && es.all (qTotB D n Γ · .BooleanType)
    | .Implies a b => qBoolTy T && qTotB D n Γ a .BooleanType && qTotB D n Γ b .BooleanType
    | .Equals a b => qBoolTy T && (qTotB D n Γ a .IntegerType && qTotB D n Γ b .IntegerType ||
        qTotB D n Γ a .BooleanType && qTotB D n Γ b .BooleanType)
    | .IfExpr c a b => qTotB D n Γ c .BooleanType && qTotB D n Γ a T && qTotB D n Γ b T
    | .ADTSelector a x => match findSel D x with
      | some (d, _, _, U) => tyBeq U T && d.ctors.length == 1 && qTotB D n Γ a (.ADTType d.name [])
      | none => false
    | _ => false

/-- Whether `body` is a universal quantifier over integers and Booleans whose body has a Boolean value
wherever the variables, those of the quantifier and the parameters `ps` of a predicate, have values of
their types (`qTotB`). -/
def predTotB (D : List Data) (ps : List (Id × Ty)) : Expr → Bool
  | .Forall qs b => (paramPairs qs).all (fun p => (primK p.2).isSome) &&
      qTotB D 1000 (paramPairs qs ++ ps) b .BooleanType
  | _ => false

theorem paramPairs_map_eq : ∀ qs : List Param,
    (paramPairs qs).map (fun p => Param.Param p.1 p.2) = qs
  | [] => rfl
  | .Param x T :: qs => by simp [paramPairs, paramPairs_map_eq qs]

section
variable {D : List Data} {O : Oracle} {P : Program}

theorem primK_qprim {T : Ty} {k : LK} (hk : primK T = some k) : QPrimTy T := by
  cases T <;> simp only [primK, reduceCtorEq] at hk
  · exact .inl rfl
  · exact .inr (.inl rfl)

theorem hasV_of_prim [FunTyping] (hO : O.Sound) {T : Ty} {k : LK} (hk : primK T = some k) {v : Value}
    {env : Env} (h : O.has_type P env v T = true) : HasV D v T := by
  cases T <;> simp only [primK, reduceCtorEq] at hk <;>
    (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases v <;> simp_all [HasV])

/-- The typing of values of parameters of the types of `primK` is well-founded, and holds exactly of
the values of these types. -/
theorem pht_prim [FunTyping] (hO : O.Sound) : ∀ {qs : List (Id × Ty)}, (∀ p ∈ qs, (primK p.2).isSome = true) →
    ∀ (env : Env) (vs : List Value),
    O.WF (.params_have_types P env vs (qs.map fun p => Param.Param p.1 p.2)) ∧
    (O.params_have_types P env vs (qs.map fun p => Param.Param p.1 p.2) = true ↔
      List.Forall₂ (fun u p => HasV D u p.2) vs qs)
  | [], _, env, [] => ⟨by wf_leaf, by simp (disch := wf_leaf) [hO.params_have_types]⟩
  | [], _, env, _ :: _ => ⟨by wf_leaf, by simp (disch := wf_leaf) [hO.params_have_types]⟩
  | _ :: _, _, env, [] => ⟨by wf_leaf, by simp (disch := wf_leaf) [hO.params_have_types]⟩
  | (x, T) :: qs, hq, env, v :: vs => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hq (x, T) List.mem_cons_self)
    have hT := primK_qprim hk
    have ih := fun env => pht_prim hO (qs := qs) (fun p hp => hq p (List.mem_cons_of_mem _ hp)) env vs
    have hw : O.WF (.params_have_types P env (v :: vs)
        (((x, T) :: qs).map fun p => Param.Param p.1 p.2)) :=
      wf_params_cons (hO.det_answer (has_type_wf_prim hT v)) fun _ => (ih _).1
    refine ⟨hw, ?_⟩
    simp only [List.map_cons] at hw ⊢
    have e : O.params_have_types P env (v :: vs) (.Param x T :: qs.map fun p => Param.Param p.1 p.2) =
        (O.has_type P env v T &&
          O.params_have_types P (env_bind env x v) vs (qs.map fun p => Param.Param p.1 p.2)) := by
      rw [hO.params_have_types _ _ _ _ hw]
    rw [e, Bool.and_eq_true, (ih _).2, List.forall₂_cons]
    exact and_congr ⟨hasV_of_prim hO hk, fun h => has_type_of_hasV_prim hO hT h _⟩ Iff.rfl

variable {G : Graph}

theorem qIntTy_eq {T : Ty} (h : qIntTy T = true) : T = .IntegerType := by
  cases T <;> simp_all [qIntTy]

theorem qBoolTy_eq {T : Ty} (h : qBoolTy T = true) : T = .BooleanType := by
  cases T <;> simp_all [qBoolTy]

theorem hasV_int_inv [FunTyping] {v : Value} (h : HasV D v .IntegerType) : ∃ k, v = .IntV k := by
  cases v <;> simp_all [HasV]

theorem hasV_bool_inv [FunTyping] {v : Value} (h : HasV D v .BooleanType) : ∃ b, v = .BoolV b := by
  cases v <;> simp_all [HasV]

/-- **An expression of `qTotB` has a value of its type**, with any fuel, where the variables have
values of their types. -/
theorem qTot_ok [FunTyping] [G.Reads] (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {A : Asm}
    (fuel : Int) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) (hB : EnvBd Γ env) :
    ∀ (n : Nat) {e : Expr} {T : Ty}, qTotB D n Γ e T = true →
      ∃ v, fevalA A G O P fuel env e = .Ok v ∧ HasV D v T
  | 0, _, _, h => by simp [qTotB] at h
  | n + 1, e, T, h => by
    have ih : ∀ {e : Expr} {T : Ty}, qTotB D n Γ e T = true →
        ∃ v, fevalA A G O P fuel env e = .Ok v ∧ HasV D v T :=
      fun h => qTot_ok hO hD hPD fuel hE hB n h
    have hint : ∀ {a : Expr}, qTotB D n Γ a .IntegerType = true →
        ∃ k, fevalA A G O P fuel env a = .Ok (.IntV k) := fun h => by
      obtain ⟨v, hv, hT⟩ := ih h
      obtain ⟨k, rfl⟩ := hasV_int_inv hT
      exact ⟨k, hv⟩
    have hbool : ∀ {a : Expr}, qTotB D n Γ a .BooleanType = true →
        ∃ b, fevalA A G O P fuel env a = .Ok (.BoolV b) := fun h => by
      obtain ⟨v, hv, hT⟩ := ih h
      obtain ⟨b, rfl⟩ := hasV_bool_inv hT
      exact ⟨b, hv⟩
    cases e <;> simp only [qTotB, Bool.and_eq_true, Bool.or_eq_true] at h <;>
      try exact absurd h Bool.false_ne_true
    case Variable x =>
      split at h
      · next U hU =>
        obtain rfl := tyBeq_eq _ _ h
        obtain ⟨v, hv⟩ := hB x U hU
        exact ⟨v, by rw [fevalA]; exact hv, hE x U hU v hv⟩
      · cases h
    case IntegerLiteral k =>
      obtain rfl := qIntTy_eq h
      exact ⟨_, by rw [fevalA], by simp [HasV]⟩
    case BooleanLiteral b =>
      obtain rfl := qBoolTy_eq h
      exact ⟨_, by rw [fevalA], by simp [HasV]⟩
    case Plus a b =>
      obtain rfl := qIntTy_eq h.1.1
      obtain ⟨_, ha⟩ := hint h.1.2; obtain ⟨_, hb⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_plus]; rfl, by simp [HasV]⟩
    case Minus a b =>
      obtain rfl := qIntTy_eq h.1.1
      obtain ⟨_, ha⟩ := hint h.1.2; obtain ⟨_, hb⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_minus]; rfl, by simp [HasV]⟩
    case Times a b =>
      obtain rfl := qIntTy_eq h.1.1
      obtain ⟨_, ha⟩ := hint h.1.2; obtain ⟨_, hb⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_times]; rfl, by simp [HasV]⟩
    case UMinus a =>
      obtain rfl := qIntTy_eq h.1
      obtain ⟨_, ha⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, arith_neg]; rfl, by simp [HasV]⟩
    case LessThan a b =>
      obtain rfl := qBoolTy_eq h.1.1
      obtain ⟨_, ha⟩ := hint h.1.2; obtain ⟨_, hb⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_lt]; rfl, by simp [HasV]⟩
    case GreaterThan a b =>
      obtain rfl := qBoolTy_eq h.1.1
      obtain ⟨_, ha⟩ := hint h.1.2; obtain ⟨_, hb⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_lt]; rfl, by simp [HasV]⟩
    case LessEquals a b =>
      obtain rfl := qBoolTy_eq h.1.1
      obtain ⟨_, ha⟩ := hint h.1.2; obtain ⟨_, hb⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_le, arith_lt]; rfl, by simp [HasV]⟩
    case GreaterEquals a b =>
      obtain rfl := qBoolTy_eq h.1.1
      obtain ⟨_, ha⟩ := hint h.1.2; obtain ⟨_, hb⟩ := hint h.2
      exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_le, arith_lt]; rfl, by simp [HasV]⟩
    case Not a =>
      obtain rfl := qBoolTy_eq h.1
      obtain ⟨_, ha⟩ := hbool h.2
      exact ⟨_, by rw [fevalA, feval_boolA]; simp only [ha]; rfl, by simp [HasV]⟩
    case And es =>
      obtain rfl := qBoolTy_eq h.1
      have hes := List.all_eq_true.mp h.2
      suffices hl : ∀ l : List Expr, (∀ a ∈ l, a ∈ es) →
          ∃ b, feval_andA A G O P fuel env l = .Ok (.BoolV b) by
        obtain ⟨b, hb⟩ := hl es fun _ h => h
        exact ⟨_, by rw [fevalA]; exact hb, by simp [HasV]⟩
      intro l
      induction l with
      | nil => intro _; exact ⟨true, by rw [feval_andA]⟩
      | cons a l ihs =>
        intro hl
        obtain ⟨c, ha⟩ := hbool (hes a (hl a List.mem_cons_self))
        obtain ⟨b, hb⟩ := ihs fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [feval_andA, feval_boolA]
        cases c <;> simp [ha, hb]
    case Or es =>
      obtain rfl := qBoolTy_eq h.1
      have hes := List.all_eq_true.mp h.2
      suffices hl : ∀ l : List Expr, (∀ a ∈ l, a ∈ es) →
          ∃ b, feval_orA A G O P fuel env l = .Ok (.BoolV b) by
        obtain ⟨b, hb⟩ := hl es fun _ h => h
        exact ⟨_, by rw [fevalA]; exact hb, by simp [HasV]⟩
      intro l
      induction l with
      | nil => intro _; exact ⟨false, by rw [feval_orA]⟩
      | cons a l ihs =>
        intro hl
        obtain ⟨c, ha⟩ := hbool (hes a (hl a List.mem_cons_self))
        obtain ⟨b, hb⟩ := ihs fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [feval_orA, feval_boolA]
        cases c <;> simp [ha, hb]
    case Implies a b =>
      obtain rfl := qBoolTy_eq h.1.1
      obtain ⟨ca, ha⟩ := hbool h.1.2; obtain ⟨cb, hb⟩ := hbool h.2
      cases ca
      · exact ⟨.BoolV true, by rw [fevalA, feval_boolA]; simp [ha], by simp [HasV]⟩
      · exact ⟨.BoolV cb, by rw [fevalA, feval_boolA, feval_boolA]; simp [ha, hb], by simp [HasV]⟩
    case Equals a b =>
      obtain rfl := qBoolTy_eq h.1
      have hab : ∃ va vb, fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Ok vb ∧
          ∃ r, O.value_eq P fuel va vb = .Ok r := by
        rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨_, ha⟩ := hint h1; obtain ⟨_, hb⟩ := hint h2
          exact ⟨_, _, ha, hb, by rw [hO.value_eq]; exact ⟨_, rfl⟩⟩
        · obtain ⟨_, ha⟩ := hbool h1; obtain ⟨_, hb⟩ := hbool h2
          exact ⟨_, _, ha, hb, by rw [hO.value_eq]; exact ⟨_, rfl⟩⟩
      obtain ⟨va, vb, ha, hb, r, hr⟩ := hab
      exact ⟨.BoolV r, by rw [fevalA]; simp only [ha, hb, hr], by simp [HasV]⟩
    case IfExpr c a b =>
      obtain ⟨cc, hc⟩ := hbool h.1.1
      obtain ⟨va, ha, hva⟩ := ih h.1.2; obtain ⟨vb, hb, hvb⟩ := ih h.2
      cases cc
      · exact ⟨vb, by rw [fevalA, feval_boolA]; simp only [hc]; simpa using hb, hvb⟩
      · exact ⟨va, by rw [fevalA, feval_boolA]; simp only [hc]; simpa using ha, hva⟩
    case ADTSelector a x =>
      split at h
      · next d i j U hx =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hU, h1⟩, ha⟩ := h
        obtain rfl := tyBeq_eq _ _ hU
        obtain ⟨w, hw, hwT⟩ := ih ha
        obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hwT
        obtain ⟨hd', hi'⟩ := findCtor_spec hc'
        obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
        obtain rfl : d' = d := data_eq_of_name hD.nodup hd' hd hname
        have hi0 : i' = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi').1; omega
        have hi1 : i = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; omega
        subst hi0 hi1
        obtain ⟨rfl, rfl⟩ : c = c' ∧ fs = fs' := by
          rw [hi] at hi'; simpa using hi'
        have hlen : vs.length = fs.length := by simpa using hvs.length_eq
        obtain ⟨v, hsel⟩ := Inox.Bridge.select_field_ok hlen hj
        have hev : fevalA A G O P fuel env (.ADTSelector a x) = .Ok v := by
          rw [fevalA_select, hw]
          simp only [Graph.select_reads]
          cases P with
          | Program fns cs ss is eq ft =>
          obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 _ _ _ _ hc'
          simp only [selectField, hlc]
          rw [select_field_params hps]
          exact hsel
        obtain ⟨j', T', hj', hvj⟩ := select_field_spec fs vs hsel
        have hfs := findSel_of hD hd hi hj'
        rw [hx] at hfs
        cases hfs
        exact ⟨v, hev, Inox.Bridge.forall₂_getElem? hvs hvj (by simp [hj'])⟩
      · cases h

/-- **A quantifier of `predTotB` holds or fails**, with any fuel, where the parameters of the predicate
have values of their types. -/
theorem ftruth_predTot [FunTyping] [G.Reads] (hO : O.Sound) (hT : O.Answered) (hD : DataOk D)
    (hPD : ProgData D P) {ps : List (Id × Ty)} {body : Expr}
    (hb : predTotB D ps body = true) {env : Env} (hE : EnvTy D ps env) (hB : EnvBd ps env) (n : Int) :
    ∃ c, ftruth G O P n env body = .Ok c := by
  cases body <;> simp only [predTotB, Bool.false_eq_true] at hb
  rename_i qs b
  obtain ⟨qs, rfl⟩ : ∃ qs', qs = qs'.map fun p => Param.Param p.1 p.2 :=
    ⟨paramPairs qs, (paramPairs_map_eq qs).symm⟩
  rw [paramPairs_map, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨hq, hb⟩ := hb
  cases env with
  | Env tys vars =>
  -- each instance at values of the types of the parameters is true or false
  have inst : ∀ vs, List.Forall₂ (fun u p => HasV D u p.2) vs qs → ∀ m, ∃ c,
      ftinstanceA (asmC G O P) G O P m (.Env tys vars) (qs.map fun p => Param.Param p.1 p.2) vs b =
        .Ok c := by
    intro vs hvs m
    obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := qs.map Prod.fst) (vs := vs)
      (by simp [forall₂_length hvs])
    have hE' := envTy_bounds hE hvs hbs
    have hB' := envBd_bounds hB hvs hbs
    obtain ⟨v, hv, hk⟩ := qTot_ok (A := asmC G O P) (G := G) hO hD hPD m hE' hB' 1000 hb
    obtain ⟨c, rfl⟩ := hasV_bool_inv hk
    have hpf : Inox.FMono.propForm b = false := by
      cases hp : Inox.FMono.propForm b
      · rfl
      · rw [Inox.FMono.feval_propForm hp] at hv; cases hv
    refine ⟨c, ?_⟩
    simp only [ftinstanceA, params_map_ids, hbs]
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, hv]
    rfl
  have hpht := fun env vs => pht_prim (P := P) (D := D) hO hq env vs
  have hwfc : ∀ env vs, O.WFC (.params_have_types P env vs (qs.map fun p => Param.Param p.1 p.2)) :=
    fun env vs => ⟨_, hT.detC_of_det (hO.det_answer (hpht env vs).1)⟩
  have hA : ∃ c, asmC G O P (.Env tys vars) (qs.map fun p => Param.Param p.1 p.2) b = some c := by
    by_cases hf : ∃ vs, List.Forall₂ (fun u p => HasV D u p.2) vs qs ∧ ∃ m,
        ftinstanceA (asmC G O P) G O P m (.Env tys vars) (qs.map fun p => Param.Param p.1 p.2) vs b =
          .Ok false
    · obtain ⟨vs, hvs, m, hm⟩ := hf
      exact ⟨false, (Inox.FLocal.asmC_false_iff hO).mpr
        ⟨vs, hwfc _ vs, ((hpht _ vs).2).mpr hvs, m, hm⟩⟩
    · refine ⟨true, (Inox.FLocal.asmC_true_iff hO).mpr fun vs hw _ => ?_⟩
      have hvs := ((hpht _ vs).2).mp (hw (hwfc _ vs))
      obtain ⟨c, hc⟩ := inst vs hvs 0
      cases c
      · exact absurd ⟨vs, hvs, 0, hc⟩ hf
      · exact ⟨0, hc⟩
  obtain ⟨c, hc⟩ := hA
  exact ⟨c, by rw [ftruthA, hc]⟩

/-- **A predicate whose body is of `predTotB` holds or fails** at arguments of the types of its
parameters, where the graph doesn't answer it. -/
theorem ptruth_total [FunTyping] [G.Reads] (hO : O.Sound) (hT : O.Answered) (hD : DataOk D)
    (hPD : ProgData D P) {g : Id} {ps : List (Id × Ty)} {body : Expr}
    (hG : G g = none) (hF : FunIn g [] (ps.map Prod.fst) body P) (hb : predTotB D ps body = true)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (ps.map Prod.snd)) :
    ∃ n c, ptruth G O P n g [] vs = .Ok c := by
  have hus : List.Forall₂ (fun u p => HasV D u p.2) vs ps := List.forall₂_map_right_iff.mp hvs
  obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
    (by simp [forall₂_length hus])
  have hp : Inox.FMono.propForm body = true := by
    cases body <;> simp only [predTotB, Bool.false_eq_true] at hb; rfl
  have hE : EnvTy D ps (.Env [] bs) := by
    have h := envTy_bounds (Γ := []) (tys := []) (vars := []) (fun x T h => by simp at h) hus hbs
    rwa [List.append_nil, append_env_nil] at h
  have hB : EnvBd ps (.Env [] bs) := by
    have h := envBd_bounds (Γ := []) (tys := []) (vars := []) (fun x T h => by simp at h) hus hbs
    rwa [List.append_nil, append_env_nil] at h
  obtain ⟨c, hc⟩ := ftruth_predTot (G := G) (P := P) hO hT hD hPD hb hE hB 0
  refine ⟨1, c, ?_⟩
  unfold ptruth
  rw [fcall_fun hG hF (by decide) _ _ hbs, Inox.FMono.feval_propForm hp]
  simp only [Inox.FMono.leafT, show ¬ (1 : Int) ≤ 0 by decide, ite_false, hp, ite_true]
  rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
  exact hc

/-- The predicates of `S` that `tot` marks hold or fail at arguments of their types, where the graph
doesn't answer them and their bodies are of `predTotB`. -/
theorem predTotal_of [FunTyping] [G.Reads] (hO : O.Sound) (hT : O.Answered) (hD : DataOk D)
    (hPD : ProgData D P) {S : List Sig} {tot : Id → Bool}
    (h : ∀ s ∈ S, s.prop = true → tot s.name = true → G s.name = none ∧
      ∃ body, FunIn s.name [] (s.params.map Prod.fst) body P ∧ predTotB D s.params body = true) :
    Inox.Rules.PredTotal G O P D S tot := by
  intro s hs hp ht vs hvs
  obtain ⟨hG, body, hF, hb⟩ := h s hs hp ht
  exact ptruth_total hO hT hD hPD hG hF hb hvs

end

/-- The predicates of the equations of `r` that `ans` doesn't name, without refinements of their
results, whose bodies are of `predTotB`. -/
def predTot (r : TermSteps) (ans : List Id) (g : Id) : Bool :=
  !ans.contains g && r.equations.any fun e =>
    (sigOf e).name == g && e.refs.isEmpty && predTotB (dataOf r) (sigOf e).params (bodyOf e)

/-- **The predicates of `predTot` of the query hold or fail** at arguments of their types, where the
graph answers no function of an equation but those of `ans`. -/
theorem predTotal_link [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hO : O.Sound) (hT : O.Answered) (hsrc : sourceCheck r = true) {G : Graph} [G.Reads]
    {ans : List Id}
    (hG : ∀ e ∈ r.equations, ans.contains (sigOf e).name = false → G (sigOf e).name = none) :
    Inox.Rules.PredTotal G O (linkProgram R r L) (dataOf r) (sigsR r) (predTot r ans) := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD (foData_of_check hsrc.1.1.1.1) hsrc.1.1.1.2
  refine predTotal_of hO hT hD (progData_programWithR _ _ _ _ _) fun s hs _ ht => ?_
  simp only [predTot, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq,
    List.isEmpty_iff] at ht
  obtain ⟨hna, e, he, ⟨⟨hn, hr⟩, hb⟩⟩ := ht
  have hsig : sigOf e ∈ sigsR r := List.mem_append_left _ (List.mem_map_of_mem he)
  obtain rfl : sigOf e = s := by
    have hnd := hS.nodup
    exact (List.inj_on_of_nodup_map hnd hsig hs hn)
  refine ⟨hG e he hna, bodyOf e, ?_, hb⟩
  have hrefs : Inox.Bridge.refsOf e = [] := by simp [Inox.Bridge.refsOf, hr]
  refine ⟨(sigOf e).params.map Prod.snd, (sigOf e).ret, ?_⟩
  have hnd' : ((sigsOf r.equations).map Sig.name).Nodup := by
    have hnd := hS.nodup
    rw [show sigsR r = sigsOf r.equations ++ freeSigs r from rfl, List.map_append] at hnd
    exact (List.nodup_append.mp hnd).1
  have h := lookup_fun_append_left (freeDefs (freeSigs r) (freeBodies R r L))
    (lookup_funOf hnd' e he)
  simpa only [funOf, hrefs, wrapRefs] using h

end Inox.Joined
