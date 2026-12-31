/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvOfTyped
public import Inox.Joined.TypedOfTy
public import Inox.Lowered.Kinds
public import Inox.Quant
public import Inox.Simplified
import all Inox.FEval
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
# The facts of the parameters of a quantifier

In the body of a quantifier, the parameters have values of their types: those are the facts
(`Fact.typed`, `Fact.prim`) that the steps of a simplification take there, for the types of
`tcvTy`, which are those whose values keep no sets, bags or maps outside of function types, that
have no type parameters, or where no type argument binds any (`Fact.noTys`). The facts around the
quantifier that say what its variables are remain, but for the variables that the parameters
shadow (`bodyFacts`, `bodyFacts_hold`).
-/

namespace Inox.Closures

open Inox.Semantics
open Inox.Simplified (Fact OfTy primValue)
open Inox.Lowered (closedTy)
open Inox.Joined (tcvTy tcvSorts openAns open_params open_type tcv_of_typed ofTy_of_tcv pCs pSs)

/-- Whether the values of the type are of a primitive type (`primValue`). -/
def primOf : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ => true
  | .RefinementType _ T _ => primOf T
  | _ => false

theorem primOf_value {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, primOf T = true → OfTy cs ss T v → primValue v = true
  | .RefinementType _ _ _, _, h, .refine hv => primOf_value (by simpa only [primOf] using h) hv
  | .IntegerType, _, _, .int _ | .BooleanType, _, _, .bool _ | .UnitType, _, _, .unit
  | .CharType, _, _, .char _ | .RealType, _, _, .real _ | .StringType, _, _, .str _
  | .BVType _ _, _, _, .bv _ => rfl

/-- Whether the fact is that no type argument binds a type parameter. -/
def isNoTys : Fact → Bool
  | .noTys => true
  | _ => false

mutual
/-- Whether the value of the term is the same with any fuel, and where the variables `xs` are bound: a
literal, a variable that isn't one of them, or a lambda that doesn't mention them, and selections of
their fields and components, tuples, conditionals, and operations on numbers, characters, strings and
Booleans of such terms. -/
def plainTerm (xs : List Id) : Expr → Bool
  | .Variable y => !xs.contains y
  | .IntegerLiteral _ | .BooleanLiteral _ | .CharLiteral _ | .BVLiteral _ _ _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
  | .Lambda ps b => xs.all fun x => !occurs_free x (.Lambda ps b)
  | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _ | .Not a | .StringLength a | .UMinus a
  | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a
  | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a => plainTerm xs a
  | .StringConcat a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .Implies a b | .Assume a b => plainTerm xs a && plainTerm xs b
  | .SubString a b c | .IfExpr a b c => plainTerm xs a && plainTerm xs b && plainTerm xs c
  | .Tuple es | .And es | .Or es => plainTerms xs es
  | _ => false
/-- `plainTerm` of each term. -/
def plainTerms (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => plainTerm xs e && plainTerms xs es
end

/-- Whether the fact remains where variables `xs` are bound, with any fuel: it says what a
variable that isn't one of them is, its value being that of a `plainTerm`, what the type parameters
are, or what the calls of a function are. -/
def keepFact (xs : List Id) : Fact → Bool
  | .noTys | .tyArgs _ | .boolFn _ => true
  | .typed x _ | .arg x _ | .prim x | .self x => !xs.contains x
  | .binds x v => !xs.contains x && plainTerm xs v
  | _ => false

/-- Whether the fact remains where variables `xs` are bound, with no less fuel (`keepFact`): the values of
terms that don't mention them remain, and so do the conditions that hold. -/
def keepUp (xs : List Id) : Fact → Bool
  | .binds x v => !xs.contains x && xs.all fun y => !occurs_free y v
  | .holds e | .outer e => xs.all fun y => !occurs_free y e
  | f => keepFact xs f

/-- The facts of the variable `x` of the type `T`, where `nt` says that no type argument binds a
type parameter. -/
def tyFacts (cs : List Constructor) (ss : List ADTSort) (nt : Bool) (x : Id) (T : Ty) : List Fact :=
  if (nt || closedTy T) && tcvTy ss (tcvSorts cs ss) (erase T) then
    .typed x T :: (if primOf T then [.prim x] else []) ++ if closedTy T then [.arg x (erase T)] else []
  else []

/-- The facts of the parameters `ps`, the first of each name. -/
def parFacts (cs : List Constructor) (ss : List ADTSort) (nt : Bool) : List Param → List Fact
  | [] => []
  | .Param x T :: ps => tyFacts cs ss nt x T ++ (parFacts cs ss nt ps).filter (keepFact [x])

/-- The facts in the body of a quantifier over `ps`, where the facts `Fs` hold around it. -/
def bodyFacts (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (ps : List Param) :
    List Fact :=
  Fs.filter (keepUp (param_ids ps)) ++ parFacts cs ss (Fs.any isNoTys) ps

/-- The facts `Fs'` hold in the body of a quantifier over `ps` where the facts `Fs` hold around
it, at the values of the parameters that aren't refuted to be of their types, with at least as much
fuel. -/
def BodyFacts (O : Oracle) (P : Program) (Fs Fs' : List Fact) (ps : List Param) : Prop :=
  ∀ (fuel : Int) (tys : List TypeBinding) (vars vars' : List Binding) (vs : List Value)
    (bs : List Binding) (m : Int), (∀ f ∈ Fs, f.Holds O P fuel (.Env tys vars)) → fuel ≤ m →
    (O.WFC (.params_have_types P (.Env tys vars') vs ps) →
      O.params_have_types P (.Env tys vars') vs ps = true) →
    bind_all (param_ids ps) vs = .Ok bs →
      ∀ f ∈ Fs', f.Holds O P m (.Env tys (append_env bs vars))

theorem bodyFacts_nil {O : Oracle} {P : Program} {Fs : List Fact} {ps : List Param} :
    BodyFacts O P Fs [] ps := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp at h

section
variable {O : Oracle} {P : Program}

theorem tyFacts_hold (hO : O.Sound) (hTW : O.Answered) {nt : Bool} {x : Id} {T : Ty}
    {tys : List TypeBinding} {vars E : List Binding} {v : Value} {m : Int}
    (hnt : nt = true → tys = []) (hv : openAns O (.has_type P (.Env tys vars) v T) = true)
    (hx : lookup_var E x = .Ok v) :
    ∀ f ∈ tyFacts (pCs P) (pSs P) nt x T, f.Holds O P m (.Env tys E) := by
  intro f hf
  unfold tyFacts at hf
  split at hf
  swap
  · simp at hf
  next hc =>
  rw [Bool.and_eq_true] at hc
  have hr : Intended.resolveT tys T = T := by
    rcases Bool.or_eq_true _ _ ▸ hc.1 with h | h
    · rw [hnt h]; exact QEquiv.resolveT_nil T
    · rw [← Intended.soundRest_resolve_eq hO.toSoundRest]; exact Lowered.resolve_closed hO tys h
  have ho : OfTy (pCs P) (pSs P) T v := by
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    have := tcv_of_typed (A := Joined.Ask.none O) hO hTW v tys T vars (by rw [hr]; exact hc.2) (open_type hTW hv)
    rw [hr] at this
    exact ofTy_of_tcv this
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨v, hx, by cases P; exact ho⟩
  · rcases List.mem_append.mp hf with hf | hf
    · split at hf
      · next hp =>
        obtain rfl := List.mem_singleton.mp hf
        exact ⟨v, hx, primOf_value hp ho⟩
      · simp at hf
    · split at hf
      · next hc' =>
        obtain rfl := List.mem_singleton.mp hf
        exact ⟨v, hx, .typed hc' hc.2 (by simpa only [openAns, decide_eq_true_eq] using hv)⟩
      · simp at hf

mutual
theorem plainTerm_eval {xs : List Id} {tys : List TypeBinding} {vars E : List Binding} {n m : Int}
    (hE : ∀ y, y ∉ xs → lookup_var E y = lookup_var vars y) : ∀ {v : Expr}, plainTerm xs v = true →
      feval noGraph O P m (.Env tys E) v = feval noGraph O P n (.Env tys vars) v
  | .Variable y, h => by
    simp only [fevalA, env_vars]
    exact hE y (by simpa [plainTerm] using h)
  | .IntegerLiteral _, _ | .BooleanLiteral _, _ | .CharLiteral _, _ | .BVLiteral _ _ _, _
  | .FractionLiteral _ _, _ | .FPLiteral _ _ _, _ | .StringLiteral _, _ | .UnitLiteral, _
  | .RoundNearestTiesToEven, _ | .RoundNearestTiesToAway, _ | .RoundTowardPositive, _
  | .RoundTowardNegative, _ | .RoundTowardZero, _ => by
    simp only [fevalA]
  | .Lambda ps b, h => by
    have ha : Inox.Local.Agree (.Lambda ps b) E vars := fun y hy => hE y fun hx => by
      simp only [plainTerm] at h
      have := List.all_eq_true.mp h y hx
      rw [hy] at this; cases this
    rw [Inox.FLocal.feval_local ha, fevalA, fevalA]
  | .TupleSelect a _, h | .ADTSelector a _, h | .IsConstructor a _, h | .Not a, h | .StringLength a, h
  | .UMinus a, h | .BVNot a, h | .BVNarrowingCast a _, h | .BVWideningCast a _, h
  | .BVUnsignedToSigned a, h | .BVSignedToUnsigned a, h | .BVToInt a, h | .IntToBV _ _ a, h => by
    have := plainTerm_eval (n := n) (m := m) (tys := tys) hE (v := a) (by simpa only [plainTerm] using h)
    simp only [fevalA, feval_boolA, feval_stringA, feval_intA, this]
  | .StringConcat a b, h | .Plus a b, h | .Minus a b, h | .Times a b, h | .Division a b, h
  | .Remainder a b, h | .Modulo a b, h | .LessThan a b, h | .GreaterThan a b, h | .LessEquals a b, h
  | .GreaterEquals a b, h | .BVAnd a b, h | .BVOr a b, h | .BVXor a b, h | .BVShiftLeft a b, h
  | .BVAShiftRight a b, h | .BVLShiftRight a b, h | .Implies a b, h | .Assume a b, h => by
    simp only [plainTerm, Bool.and_eq_true] at h
    have h1 := plainTerm_eval (n := n) (m := m) (tys := tys) hE h.1
    have h2 := plainTerm_eval (n := n) (m := m) (tys := tys) hE h.2
    simp only [fevalA, feval_boolA, feval_stringA, h1, h2]
  | .SubString a b c, h | .IfExpr a b c, h => by
    simp only [plainTerm, Bool.and_eq_true] at h
    have h1 := plainTerm_eval (n := n) (m := m) (tys := tys) hE h.1.1
    have h2 := plainTerm_eval (n := n) (m := m) (tys := tys) hE h.1.2
    have h3 := plainTerm_eval (n := n) (m := m) (tys := tys) hE h.2
    simp only [fevalA, feval_boolA, feval_stringA, feval_intA, h1, h2, h3]
  | .Tuple es, h | .And es, h | .Or es, h => by
    have := plainTerms_eval (n := n) (m := m) (tys := tys) hE (es := es) (by simpa only [plainTerm] using h)
    simp only [fevalA, this]
theorem plainTerms_eval {xs : List Id} {tys : List TypeBinding} {vars E : List Binding} {n m : Int}
    (hE : ∀ y, y ∉ xs → lookup_var E y = lookup_var vars y) : ∀ {es : List Expr}, plainTerms xs es = true →
      feval_list noGraph O P m (.Env tys E) es = feval_list noGraph O P n (.Env tys vars) es ∧
      feval_andA (asmC noGraph O P) noGraph O P m (.Env tys E) es =
        feval_andA (asmC noGraph O P) noGraph O P n (.Env tys vars) es ∧
      feval_orA (asmC noGraph O P) noGraph O P m (.Env tys E) es =
        feval_orA (asmC noGraph O P) noGraph O P n (.Env tys vars) es
  | [], _ => by simp only [feval_listA, feval_andA, feval_orA, and_self]
  | e :: es, h => by
    simp only [plainTerms, Bool.and_eq_true] at h
    have h1 := plainTerm_eval (n := n) (m := m) (tys := tys) hE h.1
    have h2 := plainTerms_eval (n := n) (m := m) (tys := tys) hE h.2
    simp only [feval_listA, feval_andA, feval_orA, feval_boolA, h1, h2, and_self]
end

theorem keepFact_hold {xs : List Id} {f : Fact} (h : keepFact xs f = true)
    {tys : List TypeBinding} {vars E : List Binding} {n m : Int}
    (hE : ∀ y, y ∉ xs → lookup_var E y = lookup_var vars y)
    (hf : f.Holds O P n (.Env tys vars)) : f.Holds O P m (.Env tys E) := by
  cases f <;> simp only [keepFact, Bool.false_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  · obtain ⟨w, hw, hv⟩ := hf
    exact ⟨w, (hE _ h.1).trans hw, (plainTerm_eval hE h.2).trans hv⟩
  · obtain ⟨w, hw, hp⟩ := hf
    exact ⟨w, (hE _ h).trans hw, hp⟩
  · obtain ⟨w, hw, hp⟩ := hf
    exact ⟨w, (hE _ h).trans hw, hp⟩
  · exact hf
  · exact hf
  · obtain ⟨w, hw, hp⟩ := hf
    exact ⟨w, (hE _ h).trans hw, hp⟩
  · exact hf
  · obtain ⟨w, hw, hp⟩ := hf
    exact ⟨w, (hE _ h).trans hw, hp⟩

theorem keepUp_hold (hO : O.Sound) {xs : List Id} {f : Fact} (h : keepUp xs f = true)
    {tys : List TypeBinding} {vars E : List Binding} {n m : Int} (hnm : n ≤ m)
    (hE : ∀ y, y ∉ xs → lookup_var E y = lookup_var vars y)
    (hf : f.Holds O P n (.Env tys vars)) : f.Holds O P m (.Env tys E) := by
  have up : ∀ {e : Expr} {v : Value}, (xs.all fun y => !occurs_free y e) = true →
      feval noGraph O P n (.Env tys vars) e = .Ok v → feval noGraph O P m (.Env tys E) e = .Ok v :=
    fun {e v} he hv => by
      have hl : feval noGraph O P m (.Env tys E) e = feval noGraph O P m (.Env tys vars) e :=
        Inox.FLocal.feval_local (fun z hz => hE z fun hx => by
          have := List.all_eq_true.1 he z hx
          rw [hz] at this
          cases this) _
      rw [hl]
      exact (Inox.FMono.feval_mono_all hO hnm e _).ok hv
  cases f with
  | binds x v =>
    simp only [keepUp, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    obtain ⟨w, hw, hv⟩ := hf
    exact ⟨w, (hE _ h.1).trans hw, up h.2 hv⟩
  | holds e | outer e => exact up h hf
  | _ => exact keepFact_hold (by simpa only [keepUp] using h) hE hf

theorem parFacts_hold (hO : O.Sound) (hTW : O.Answered) {nt : Bool} {tys : List TypeBinding}
    (hnt : nt = true → tys = []) {m : Int} {vars : List Binding} :
    ∀ {ps : List Param} {vs : List Value} {vars' bs : List Binding},
      openAns O (.params_have_types P (.Env tys vars') vs ps) = true →
      bind_all (param_ids ps) vs = .Ok bs →
      ∀ f ∈ parFacts (pCs P) (pSs P) nt ps, f.Holds O P m (.Env tys (append_env bs vars))
  | [], _, _, _, _, _, f, hf => by simp [parFacts] at hf
  | .Param x T :: ps, [], _, _, _, hb, _, _ => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, vars', bs, hp, hb, f, hf => by
    have hp := open_params hTW hp
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at hp
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs =>
      cases hb
      simp only [parFacts, List.mem_append, List.mem_filter] at hf
      rcases hf with hf | ⟨hf, hk⟩
      · exact tyFacts_hold hO hTW hnt hp.1 (by simp [append_env, lookup_var]) f hf
      · refine keepFact_hold (n := m) (vars := append_env bs' vars) hk (fun y hy => ?_)
          (parFacts_hold hO hTW hnt hp.2 hbs f hf)
        have hy : ¬ y = x := by simpa using hy
        simp only [append_env, lookup_var, hy, dite_false]
    · cases hb
    · cases hb

theorem bodyFacts_hold (hO : O.Sound) (hTW : O.Answered) (Fs : List Fact) (ps : List Param) :
    BodyFacts O P Fs (bodyFacts (pCs P) (pSs P) Fs ps) ps := by
  intro fuel tys vars vars' vs bs m hF hm hvs hb f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨hf, hk⟩ := List.mem_filter.mp hf
    refine keepUp_hold hO hk hm (fun y hy => ?_) (hF f hf)
    exact Inox.Bridge.lookup_bind_not vars hb hy
  · refine parFacts_hold hO hTW (fun h => ?_) (vars' := vars') ?_ hb f hf
    · obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
      cases f <;> simp only [isNoTys, Bool.false_eq_true] at h
      exact hF _ hf
    · simp only [openAns, decide_eq_true_eq]
      intro hd
      have h1 := hTW.detC _ _ hd
      have h2 := hvs ⟨_, hd⟩
      exact absurd (h1.symm.trans h2) (by simp)

end

end Inox.Closures

namespace Inox.Joined

open Inox.Semantics

/-- The values of the variables, of their types, by their names. -/
theorem bind_lookup_typed {Q : Value → Ty → Prop} :
    ∀ (ps : List (Id × Ty)) (vs : List Value)
    (bs : List Binding), bind_all (ps.map Prod.fst) vs = .Ok bs →
    List.Forall₂ Q vs (ps.map Prod.snd) →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ Q v T
  | [], _, _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, v :: vs, bs, h, .cons hv hvs, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    split at h
    · next bs' hbs' =>
      cases h
      by_cases hxy : x = y
      · subst hxy
        simp only [List.lookup_cons_self, Option.some.injEq] at hx
        subst hx
        exact ⟨v, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hv⟩
      · have hx' : ps.lookup x = some T := by
          have hb : (x == y) = false := beq_false_of_ne hxy
          simp only [List.lookup, hb] at hx
          exact hx
        obtain ⟨w, hw, hwT⟩ := bind_lookup_typed ps vs bs' hbs' hvs x T hx'
        exact ⟨w, by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw, hwT⟩
    · cases h
    · cases h

theorem lookup_map_snd {f : Id → Ty → Ty} :
    ∀ (l : List (Id × Ty)) (x : Id),
      (l.map fun p => (p.1, f p.1 p.2)).lookup x = (l.lookup x).map (f x)
  | [], _ => rfl
  | (y, T) :: l, x => by
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := beq_false_of_ne h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_snd l x

end Inox.Joined
